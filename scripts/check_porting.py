#!/usr/bin/env python3
"""
Iris-Lean Porting Completeness Checker

Compares Iris-Rocq definitions against Iris-Lean's @[rocq_alias] annotations
to track porting progress across multiple repositories.

Usage:
  python3 scripts/check_porting.py [options]

Options:
  --format stale|csv|html     Output format (default: stale)
  --output PATH               Output file path
  --rocq-commit REPO=SHA      Repository revision override (repeatable)
  --no-build                  Skip running lake exe dumpPortingData
  --cache-dir DIR             Cache directory (default: .lake/iris-rocq-cache)
"""

from __future__ import annotations

import argparse
import csv
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import urllib.error
import urllib.request
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

# ============================================================================
# Configuration
# ============================================================================

# The Lean package root (contains lakefile.toml and .lake/).
LEAN_PKG_DIR = Path(__file__).parent.parent / "Iris"

GITHUB_WEB_BASE = "https://github.com/leanprover-community/iris-lean"


@dataclass(frozen=True)
class Repo:
    """An upstream Rocq/Coq repository tracked by this checker."""
    id: str
    project: str        # URL-encoded project path, e.g. "iris%2Firis"
    api_base: str
    web_base: str
    revision_file: str  # filename under scripts/, e.g. "ROCQ_REVISION"
    local_path: str = ""

    @property
    def revision(self) -> str:
        """The pinned commit SHA, from `scripts/<revision_file>`."""
        rev_path = Path(__file__).parent / self.revision_file
        if rev_path.exists():
            return rev_path.read_text().strip()
        return "0" * 40

    def commit_url(self, commit: str) -> str:
        return f"{self.web_base}/-/commit/{commit}"

    def blob_url(self, commit: str, path: str) -> str:
        return f"{self.web_base}/-/blob/{commit}/{path}"

    def archive_url(self, sha: str) -> str:
        return (f"{self.api_base}/projects/{self.project}"
                f"/repository/archive.tar.gz?sha={sha}")

    def commit_api_url(self, ref: str) -> str:
        return f"{self.api_base}/projects/{self.project}/repository/commits/{ref}"


CONFIG_PATH = Path(__file__).parent / "porting_config.json"


@dataclass(frozen=True)
class Package:
    """A tracked directory of a Repo, named on the report by `dir`."""
    dir: str
    repo: str           # id of the owning Repo
    prefix: str = ""
    folders: tuple[str, ...] = ()
    ignored_dirs: tuple[str, ...] = ()

    def arg(self, folder: str = "") -> str:
        """This package's directory argument, or one of its folders'."""
        if folder:
            return self.prefix + folder
        return self.prefix.rstrip(".") or self.dir


def load_config(path: Path = CONFIG_PATH) -> tuple[dict[str, Repo], list[Package]]:
    """Read the config shared with `Iris/Std/RocqPorting.lean`."""
    cfg = json.loads(path.read_text())
    repos = {
        r["id"]: Repo(
            id=r["id"],
            project=r["project"],
            api_base=r["apiBase"],
            web_base=r["webBase"],
            revision_file=r["revisionFile"],
            local_path=r.get("localPath", ""),
        )
        for r in cfg.get("repos", [])
    }
    if "repo" in cfg and not repos:
        r = cfg["repo"]
        repos["iris"] = Repo(
            id="iris",
            project=r["project"],
            api_base=r["apiBase"],
            web_base=r["webBase"],
            revision_file="ROCQ_REVISION",
        )

    packages = [
        Package(
            dir=p["dir"],
            repo=p.get("repo", "iris"),
            prefix=p.get("prefix", ""),
            folders=tuple(p.get("folders", ())),
            ignored_dirs=tuple(p.get("ignoredDirs", ())),
        )
        for p in cfg.get("packages", [])
    ]
    return repos, packages


REPOS, PACKAGES = load_config()

# HTML report template, kept separate for readability.
TEMPLATE_PATH = Path(__file__).parent / "report_template.html"


def log(msg: str) -> None:
    print(msg, file=sys.stderr)


def package_of(rel_path: str, repo_id: str = "") -> Package | None:
    """The package owning a tarball-relative or repo-relative path, or None if untracked."""
    for p in PACKAGES:
        if repo_id and p.repo != repo_id:
            continue
        if rel_path.startswith(p.dir + "/") or rel_path == p.dir:
            return p
    return None


def package_of_name(name: str) -> Package | None:
    """The package whose prefix claims a qualified name; longest prefix wins."""
    matches = [p for p in PACKAGES if p.prefix and name.startswith(p.prefix)]
    if matches:
        return max(matches, key=lambda p: len(p.prefix))
    return next((p for p in PACKAGES if not p.prefix), None)


def directory_args() -> list[str]:
    """Accepted `#rocq_ignore_file` / `#rocq_concept` directories."""
    return [a for p in PACKAGES
            for a in (p.arg(), *(p.arg(f) for f in p.folders)) if a]


def is_directory_arg(folder: str) -> bool:
    """Whether `folder` names a tracked directory."""
    return folder.rstrip("/") in directory_args()


def qualify(name: str, rel_path: str, repo_id: str = "") -> str:
    """Prefix a parsed definition name with its package's prefix."""
    pkg = package_of(rel_path, repo_id)
    return (pkg.prefix if pkg else "") + name


def unqualify(name: str, rel_path: str, repo_id: str = "") -> str:
    """Strip that prefix again for display."""
    pkg = package_of(rel_path, repo_id)
    return name.removeprefix(pkg.prefix) if pkg and pkg.prefix else name


def split_path(rel_path: str, repo_id: str = "") -> tuple[str, str, str]:
    """Split a tracked .v path into (package, folder, filename)."""
    pkg = package_of(rel_path, repo_id)
    if pkg is None:
        return "", "", rel_path
    folder, _, filename = rel_path[len(pkg.dir) + 1:].rpartition("/")
    head, _, rest = folder.partition("/")
    return pkg.dir, head, f"{rest}/{filename}" if rest else filename


def folder_path(folder: str, file: str) -> str:
    """Resolve a directory argument plus a relative file to a tarball path."""
    folder = folder.rstrip("/")
    for pkg in PACKAGES:
        if folder == pkg.arg():
            return f"{pkg.dir}/{file}"
        for sub in pkg.folders:
            if folder == pkg.arg(sub):
                return f"{pkg.dir}/{sub}/{file}"
    raise ValueError(f"{folder!r} is not a tracked directory; "
                     f"expected one of {directory_args()}")


def _repo_for(filepath: str) -> Repo:
    pkg = package_of(filepath)
    if pkg and pkg.repo in REPOS:
        return REPOS[pkg.repo]
    return next(iter(REPOS.values()))


# ============================================================================
# Rocq Definition Parsing
# ============================================================================

_DEF_KEYWORDS = (
    r"Definition|Lemma|Theorem|Instance|Class|Record|Structure|"
    r"Inductive|Fixpoint|CoFixpoint|Variant|Corollary|Proposition|"
    r"Fact|Remark|Example|Canonical\s+Structure|Parameter|Axiom"
)

_DEF_RE = re.compile(
    rf"^\s*(?:(?:Global|Local|Program|#\[(?:export|global)\])\s+)*"
    rf"(?:{_DEF_KEYWORDS})\s+"
    rf"(\w[\w']*)",
    re.MULTILINE,
)

_WITH_DEF_RE = re.compile(r"^with\s+(\w[\w']*)\s*(?=[({:])")

_MODULE_START_RE = re.compile(r"^\s*Module\s+(?:Type\s+|Export\s+|Import\s+)?(\w+)", re.MULTILINE)
_SECTION_START_RE = re.compile(r"^\s*Section\s+(\w+)", re.MULTILINE)
_END_RE = re.compile(r"^\s*End\s+(\w+)\s*\.", re.MULTILINE)

_SKIP_RE = re.compile(
    r"^\s*(?:Notation|Ltac|Ltac2|Tactic\s+Notation|Hint|Arguments|"
    r"Typeclasses\s+(?:Opaque|Transparent)|"
    r"Existing\s+Instance|Params|"
    r"(?:Declare|Delimit|Bind|Open|Close)\s+Scope|"
    r"Coercion|Import|Export|Require|From|Set|Unset)\b"
)


def _strip_comments(text: str) -> str:
    out: list[str] = []
    depth = 0
    i = 0
    while i < len(text):
        if text[i : i + 2] == "(*":
            depth += 1
            i += 2
        elif text[i : i + 2] == "*)" and depth > 0:
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def parse_rocq_file(text: str) -> list[str]:
    text = _strip_comments(text)
    text = re.sub(r"^with[ \t]*\n[ \t]*", "with ", text, flags=re.MULTILINE)

    names: list[str] = []
    module_stack: list[str] = []
    section_names: set[str] = set()

    for line in text.split("\n"):
        if m := _MODULE_START_RE.match(line):
            module_stack.append(m.group(1))
            continue

        if m := _SECTION_START_RE.match(line):
            section_names.add(m.group(1))
            continue

        if m := _END_RE.match(line):
            name = m.group(1)
            if name in section_names:
                section_names.discard(name)
            elif module_stack and module_stack[-1] == name:
                module_stack.pop()
            continue

        if _SKIP_RE.match(line):
            continue

        if m := _DEF_RE.match(line) or _WITH_DEF_RE.match(line):
            ident = m.group(1)
            qualified = ".".join([*module_stack, ident]) if module_stack else ident
            names.append(qualified)

    return names


# ============================================================================
# Iris-Rocq Download and Cache
# ============================================================================

_FULL_SHA_RE = re.compile(r"[0-9a-f]{40}\Z")


def _resolve_commit(repo: Repo, ref: str) -> str:
    if _FULL_SHA_RE.match(ref):
        return ref
    try:
        with urllib.request.urlopen(repo.commit_api_url(ref), timeout=30) as resp:
            return json.loads(resp.read())["id"]
    except Exception as e:
        reason = f"HTTP {e.code}" if isinstance(e, urllib.error.HTTPError) else e
        raise SystemExit(
            f"Error: could not resolve '{ref}' via {repo.web_base} ({reason}).\n"
            f"Pass a full 40-character SHA to work offline."
        )


def download_repo_defs(repo: Repo, commit: str, cache_dir: Path) -> tuple[dict[str, list[str]], str]:
    """Download or scan local files for one repo. Returns (file -> names, resolved sha)."""
    if repo.local_path and Path(repo.local_path).exists():
        local_dir = Path(repo.local_path)
        log(f"Using local repository for '{repo.id}' at {local_dir}")
        definitions: dict[str, list[str]] = {}
        for v_file in local_dir.rglob("*.v"):
            rel_path = str(v_file.relative_to(local_dir))
            pkg = package_of(rel_path, repo.id)
            if pkg is None:
                continue
            text = v_file.read_text(encoding="utf-8", errors="replace")
            names = parse_rocq_file(text)
            defs = [qualify(n, rel_path, repo.id) for n in names]
            if defs:
                definitions[rel_path] = defs
        total_defs = sum(len(v) for v in definitions.values())
        log(f"Parsed {total_defs} definitions from {len(definitions)} local files ({repo.id})")
        return definitions, repo.revision

    resolved = _resolve_commit(repo, commit)
    if resolved != commit:
        log(f"Resolved '{commit}' -> {resolved} ({repo.id})")

    cache_file = cache_dir / repo.id / resolved / "rocq_definitions.json"
    if cache_file.exists():
        log(f"Using cached {repo.id} definitions from {cache_file}")
        with open(cache_file) as f:
            return json.load(f), resolved

    log(f"Downloading {repo.id} at {resolved}...")
    try:
        with urllib.request.urlopen(repo.archive_url(resolved), timeout=120) as resp:
            tarball_data = resp.read()
    except Exception as e:
        reason = f"HTTP {e.code}" if isinstance(e, urllib.error.HTTPError) else e
        msg = [f"Error: could not download {repo.web_base} at '{resolved}' ({reason}).",
               f"Nothing cached for this revision either ({cache_file})."]
        others = sorted(p.name for p in cache_dir.glob(f"{repo.id}/*")
                        if (p / "rocq_definitions.json").exists())
        if others:
            msg.append(f"Cached {repo.id} revisions you can use:")
            msg += [f"  {o}" for o in others]
        raise SystemExit("\n".join(msg))
    log(f"Downloaded {len(tarball_data) / 1024:.0f} KB, parsing...")

    definitions: dict[str, list[str]] = {}
    with tarfile.open(fileobj=io.BytesIO(tarball_data), mode="r:gz") as tf:
        for member in tf.getmembers():
            if not member.isfile() or not member.name.endswith(".v"):
                continue
            parts = member.name.split("/", 1)
            if len(parts) < 2:
                continue
            rel_path = parts[1]
            pkg = package_of(rel_path, repo.id)
            if pkg is None:
                continue
            fobj = tf.extractfile(member)
            if fobj is None:
                continue
            names = parse_rocq_file(fobj.read().decode("utf-8", errors="replace"))
            defs = [qualify(n, rel_path, repo.id) for n in names]
            if defs:
                definitions[rel_path] = defs

    cache_file.parent.mkdir(parents=True, exist_ok=True)
    with open(cache_file, "w") as f:
        json.dump(definitions, f, indent=2)

    total_defs = sum(len(v) for v in definitions.values())
    log(f"Parsed {total_defs} definitions from {len(definitions)} files ({repo.id})")
    return definitions, resolved


def download_all(
    commit_overrides: dict[str, str], cache_dir: Path
) -> tuple[dict[str, list[str]], dict[str, str]]:
    """Download/scan every repo with at least one tracked package.

    Returns (merged file -> names, repo id -> resolved sha).
    """
    all_defs: dict[str, list[str]] = {}
    resolved: dict[str, str] = {}
    for repo_id in sorted({p.repo for p in PACKAGES}):
        repo = REPOS[repo_id]
        commit = commit_overrides.get(repo_id, repo.revision)
        defs, sha = download_repo_defs(repo, commit, cache_dir)
        all_defs.update(defs)
        resolved[repo_id] = sha
    return all_defs, resolved


# ============================================================================
# Lean Data
# ============================================================================

def run_lake_dump(output_path: str = ".lake/porting_data.json") -> None:
    log("Running lake exe dumpPortingData...")
    result = subprocess.run(
        ["lake", "exe", "dumpPortingData", output_path],
        capture_output=True, text=True,
        cwd=LEAN_PKG_DIR,
    )
    if result.returncode != 0:
        log(f"Error running lake exe dumpPortingData:\n{result.stderr}")
        sys.exit(1)
    log(result.stdout.strip())


@dataclass
class ConceptEntry:
    dir: str
    feature: str
    subfeature: str
    status: str
    reason: str


@dataclass
class LeanData:
    aliases: dict[str, str]
    ignores: dict[str, str]
    ignored_files: dict[str, str]
    concepts: list[ConceptEntry]


def load_lean_data(json_path: str) -> LeanData:
    with open(json_path) as f:
        data = json.load(f)
    bad = sorted({e["folder"] for e in data.get("ignored_files", [])
                  + data.get("concepts", []) if not is_directory_arg(e["folder"])})
    if bad:
        raise SystemExit(
            f"Error: unknown #rocq_ignore_file / #rocq_concept "
            f"{'directories' if len(bad) > 1 else 'directory'} {', '.join(map(repr, bad))}.\n"
            f"Expected one of: {', '.join(directory_args())}"
        )
    aliases = {a["rocq"]: a["lean"] for a in data["aliases"]}
    ignores = {i["rocq"]: i["reason"] for i in data["ignores"]}
    ignored_files = {
        folder_path(e["folder"], e["file"]): e["reason"]
        for e in data.get("ignored_files", [])
    }
    concepts = [
        ConceptEntry(
            dir=c["folder"], feature=c["feature"],
            subfeature=c.get("subfeature") or "",
            status=c["status"], reason=c["reason"],
        )
        for c in data.get("concepts", [])
    ]
    return LeanData(aliases, ignores, ignored_files, concepts)


# ============================================================================
# Report
# ============================================================================

@dataclass
class ReportEntry:
    rocq_file: str
    rocq_name: str
    status: str
    lean_name: str = ""
    reason: str = ""


@dataclass
class Report:
    entries: list[ReportEntry] = field(default_factory=list)
    concepts: list[ConceptEntry] = field(default_factory=list)
    rocq_commits: dict[str, str] = field(default_factory=dict)
    lean_rev: str = ""
    total_rocq: int = 0

    def count(self, status: str) -> int:
        return sum(1 for e in self.entries if e.status == status)

    def by_status(self, status: str) -> list[ReportEntry]:
        return [e for e in self.entries if e.status == status]


def compute_report(
    rocq_defs: dict[str, list[str]],
    aliases: dict[str, str],
    ignores: dict[str, str],
    ignored_files: dict[str, str],
    concepts: list[ConceptEntry],
    rocq_commits: dict[str, str],
    lean_rev: str = "Local",
) -> Report:
    report = Report(rocq_commits=rocq_commits, lean_rev=lean_rev, concepts=concepts)

    name_to_file: dict[str, str] = {}
    for filepath, names in rocq_defs.items():
        for name in names:
            name_to_file[name] = filepath
    report.total_rocq = len(name_to_file)

    for name, filepath in sorted(name_to_file.items()):
        pkg = package_of(filepath)
        in_ignored_dir = pkg is not None and split_path(filepath)[1] in pkg.ignored_dirs
        if name in aliases:
            report.entries.append(ReportEntry(filepath, name, "ported", lean_name=aliases[name]))
        elif name in ignores or filepath in ignored_files or in_ignored_dir:
            if name in ignores:
                reason = ignores[name]
            elif filepath in ignored_files:
                reason = f"file ignored: {ignored_files[filepath]}"
            else:
                reason = f"directory ignored"
            report.entries.append(ReportEntry(filepath, name, "ignored", reason=reason))
        else:
            report.entries.append(ReportEntry(filepath, name, "missing"))

    all_rocq = set(name_to_file)
    for name, lean_name in sorted(aliases.items()):
        if name not in all_rocq:
            report.entries.append(ReportEntry("", name, "stale_alias", lean_name=lean_name))
    for name, reason in sorted(ignores.items()):
        if name not in all_rocq:
            report.entries.append(ReportEntry("", name, "stale_ignore", reason=reason))

    return report


# ============================================================================
# Output: Stale names
# ============================================================================

def output_stale(report: Report, out=sys.stdout) -> None:
    p = lambda *a, **kw: print(*a, file=out, **kw)

    p(f"Lean revision:                 {report.lean_rev}")
    commits_str = ", ".join(f"{rid}@{sha[:12]}" for rid, sha in sorted(report.rocq_commits.items()))
    p(f"Checked against Rocq revisions: {commits_str}")
    p()

    stale_aliases = sorted(report.by_status("stale_alias"), key=lambda e: e.rocq_name)
    stale_ignores = sorted(report.by_status("stale_ignore"), key=lambda e: e.rocq_name)

    if not stale_aliases and not stale_ignores:
        p("No stale entries.")
        return

    p(f"Stale aliases ({len(stale_aliases)}):")
    for e in stale_aliases:
        p(f"  {e.rocq_name}")
    p()
    p(f"Stale ignores ({len(stale_ignores)}):")
    for e in stale_ignores:
        p(f"  {e.rocq_name}")


# ============================================================================
# Output: CSV
# ============================================================================

def output_csv(report: Report, path: str) -> None:
    fh = open(path, "w", newline="") if path != "-" else sys.stdout
    writer = csv.writer(fh)
    writer.writerow(["rocq_file", "rocq_name", "status", "lean_name", "reason"])
    for e in report.entries:
        writer.writerow([e.rocq_file, e.rocq_name, e.status, e.lean_name, e.reason])
    if path != "-":
        fh.close()
        log(f"Wrote CSV to {path}")


# ============================================================================
# Output: HTML
# ============================================================================

_COLGROUP = (
    '<colgroup><col class="col-name"><col class="col-status">'
    '<col class="col-detail"></colgroup>'
)

_BADGE_CLS = {
    "ported": "badge-ported",
    "ignored": "badge-ignored",
    "missing": "badge-missing",
    "stale_alias": "badge-stale",
    "stale_ignore": "badge-stale",
}


def _render_entry_row(e: ReportEntry) -> str:
    badge = _BADGE_CLS.get(e.status, "")
    detail = e.lean_name if e.status == "ported" else e.reason
    short = unqualify(e.rocq_name, e.rocq_file)
    return (
        f'<tr class="entry {e.status}" data-name="{e.rocq_name}">'
        f"<td>{short}</td>"
        f'<td><span class="badge {badge}"></span></td>'
        f'<td><div class="detail-scroll">{detail}</div></td></tr>'
    )


def _stats_html(n_ported: int, n_ignored: int, n_total: int) -> str:
    n_done = n_ported + n_ignored
    pct = n_done / n_total * 100 if n_total else 0
    pct_ported = n_ported / n_total * 100 if n_total else 0
    pct_ignored = n_ignored / n_total * 100 if n_total else 0
    return (
        f'<span class="section-stats">{n_done}/{n_total} ({pct:.0f}%)</span>'
        f'<span class="mini-bar">'
        f'<span class="mini-bar-fill ported" style="width:{pct_ported:.2f}%"></span>'
        f'<span class="mini-bar-fill ignored" style="width:{pct_ignored:.2f}%"></span>'
        f'</span>'
    )


def _render_file_section(
    filepath: str, entries: list[ReportEntry], rocq_commits: dict[str, str]
) -> str:
    filename = split_path(filepath)[2]
    n_ported = sum(1 for e in entries if e.status == "ported")
    n_ignored = sum(1 for e in entries if e.status == "ignored")
    n_total = len(entries)
    repo = _repo_for(filepath)
    commit = rocq_commits.get(repo.id, repo.revision)
    link = repo.blob_url(commit, filepath)

    rows = "".join(
        _render_entry_row(e)
        for e in sorted(entries, key=lambda x: (x.status != "missing", x.rocq_name))
    )

    return (
        f'<div class="file-section">'
        f'<div class="section-header" onclick="toggle(this)">'
        f'<span class="arrow">&#9654;</span>'
        f'<code class="file-name">{filename}</code>'
        f'<a class="file-link" href="{link}" target="_blank"'
        f' onclick="event.stopPropagation()">[src]</a>'
        f'{_stats_html(n_ported, n_ignored, n_total)}'
        f"</div>"
        f'<table class="file-table">{_COLGROUP}'
        f"<thead><tr><th>Rocq Name</th><th>Status</th><th>Details</th></tr></thead>"
        f"<tbody>{rows}</tbody></table></div>"
    )


def _render_concept_section(
    feature: str, entries: list[ConceptEntry],
) -> str:
    top = [e for e in entries if not e.subfeature]
    subs = [e for e in entries if e.subfeature]

    items = subs if subs else top
    n_ported = sum(1 for e in items if e.status == "ported")
    n_ignored = sum(1 for e in items if e.status == "ignored")
    n_total = len(items)

    top_reason = top[0].reason if top else ""
    top_status = top[0].status if top else ""

    rows = ""
    if subs:
        for e in sorted(subs, key=lambda x: (x.status != "missing", x.subfeature)):
            badge = _BADGE_CLS.get(e.status, "")
            rows += (
                f'<tr class="entry {e.status}" data-name="{e.subfeature}">'
                f"<td>{e.subfeature}</td>"
                f'<td><span class="badge {badge}"></span></td>'
                f'<td><div class="detail-scroll">{e.reason}</div></td></tr>'
            )
    elif top:
        badge = _BADGE_CLS.get(top_status, "")
        rows = (
            f'<tr class="entry {top_status}" data-name="{feature}">'
            f"<td>{feature}</td>"
            f'<td><span class="badge {badge}"></span></td>'
            f'<td><div class="detail-scroll">{top_reason}</div></td></tr>'
        )

    return (
        f'<div class="file-section">'
        f'<div class="section-header" onclick="toggle(this)">'
        f'<span class="arrow">&#9654;</span>'
        f'<code class="file-name">{feature}</code>'
        f'{_stats_html(n_ported, n_ignored, n_total)}'
        f"</div>"
        f'<table class="file-table">{_COLGROUP}'
        f"<thead><tr><th>Name</th><th>Status</th><th>Details</th></tr></thead>"
        f"<tbody>{rows}</tbody></table></div>"
    )


def _render_folder_section(
    folder: str,
    file_sections: list[tuple[str, str]],
    concept_sections: list[tuple[str, str]],
    folder_ported: int,
    folder_ignored: int,
    folder_total: int,
) -> str:
    children = sorted(concept_sections, key=lambda x: x[0]) + sorted(file_sections, key=lambda x: x[0])
    children_html = "\n".join(html for _, html in children)

    return (
        f'<div class="folder-section">'
        f'<div class="section-header" onclick="toggle(this)">'
        f'<span class="arrow">&#9654;</span>'
        f'<code class="folder-name">{folder}/</code>'
        f'{_stats_html(folder_ported, folder_ignored, folder_total)}'
        f"</div>"
        f'<div class="folder-children">{children_html}</div>'
        f"</div>"
    )


def _render_package_section(
    package: str,
    children: list[str],
    ported: int,
    ignored: int,
    total: int,
) -> str:
    return (
        f'<div class="package-section open">'
        f'<div class="section-header package-header" onclick="toggle(this)">'
        f'<span class="arrow">&#9654;</span>'
        f'<code class="package-name">{package}</code>'
        f'{_stats_html(ported, ignored, total)}'
        f"</div>"
        f'<div class="package-children">{"".join(children)}</div>'
        f"</div>"
    )


def _render_stale_section(entries: list[ReportEntry]) -> str:
    if not entries:
        return ""

    by_package: dict[str, list[ReportEntry]] = defaultdict(list)
    for e in entries:
        pkg = package_of_name(e.rocq_name)
        by_package[pkg.dir if pkg else ""].append(e)

    groups = ""
    for package in [p.dir for p in PACKAGES] + [""]:
        group = by_package.get(package)
        if not group:
            continue
        rows = "".join(_render_entry_row(e) for e in group)
        groups += (
            f'<div class="file-section open">'
            f'<div class="section-header" onclick="toggle(this)">'
            f'<span class="arrow">&#9654;</span>'
            f'<code class="file-name">{package or "(unknown package)"}</code>'
            f'<span class="section-stats">{len(group)} entries</span></div>'
            f'<table class="file-table" style="display:table">{_COLGROUP}'
            f"<thead><tr><th>Name</th><th>Status</th><th>Details</th></tr></thead>"
            f"<tbody>{rows}</tbody></table></div>"
        )

    return (
        f'<div class="folder-section open">'
        f'<div class="section-header" onclick="toggle(this)">'
        f'<span class="arrow">&#9654;</span>'
        f'<code class="folder-name">Stale Entries</code>'
        f'<span class="section-stats">{len(entries)} entries</span></div>'
        f'<div class="folder-children">{groups}</div>'
        f"</div>"
    )


def output_html(report: Report, path: str) -> None:
    files_data: dict[str, list[ReportEntry]] = defaultdict(list)
    stale_entries: list[ReportEntry] = []
    for e in report.entries:
        if e.status in ("stale_alias", "stale_ignore"):
            stale_entries.append(e)
        elif e.rocq_file:
            files_data[e.rocq_file].append(e)

    total = report.total_rocq
    ported = report.count("ported")
    ignored = report.count("ignored")
    done = ported + ignored
    pct = done / total * 100 if total else 0
    pct_ported = ported / total * 100 if total else 0
    pct_ignored = ignored / total * 100 if total else 0

    concept_groups: dict[tuple[str, str], list[ConceptEntry]] = defaultdict(list)
    for c in report.concepts:
        concept_groups[(c.dir, c.feature)].append(c)

    Key = tuple[str, str]
    folder_files: dict[Key, list[tuple[str, str]]] = defaultdict(list)
    folder_concepts: dict[Key, list[tuple[str, str]]] = defaultdict(list)
    folder_stats: dict[Key, dict[str, int]] = defaultdict(
        lambda: {"ported": 0, "ignored": 0, "total": 0}
    )

    def add_stats(key: Key, entries: list) -> None:
        folder_stats[key]["ported"] += sum(1 for e in entries if e.status == "ported")
        folder_stats[key]["ignored"] += sum(1 for e in entries if e.status == "ignored")
        folder_stats[key]["total"] += len(entries)

    for fp, entries in files_data.items():
        package, folder, display = split_path(fp)
        key = (package, folder)
        add_stats(key, entries)
        folder_files[key].append((display, _render_file_section(fp, entries, report.rocq_commits)))

    for (dir_path, feature), entries in concept_groups.items():
        package, folder, _ = split_path(folder_path(dir_path.rstrip("/"), "_"))
        subs = [e for e in entries if e.subfeature]
        items = subs if subs else [e for e in entries if not e.subfeature]
        key = (package, folder)
        add_stats(key, items)
        folder_concepts[key].append((dir_path + feature, _render_concept_section(feature, entries)))

    all_keys = sorted(set(folder_files) | set(folder_concepts) | set(folder_stats))
    sections = []
    for package in (p.dir for p in PACKAGES):
        keys = [k for k in all_keys if k[0] == package]
        if not keys:
            continue
        children: list[str] = [
            _render_folder_section(
                folder, folder_files.get((package, folder), []),
                folder_concepts.get((package, folder), []),
                folder_stats[(package, folder)]["ported"],
                folder_stats[(package, folder)]["ignored"],
                folder_stats[(package, folder)]["total"],
            )
            for _, folder in keys if folder
        ]
        root = (package, "")
        if root in folder_stats:
            loose = sorted(folder_concepts.get(root, [])) + sorted(folder_files.get(root, []))
            children.extend(html for _, html in loose)
        sections.append(_render_package_section(
            package, children,
            *(sum(folder_stats[k][s] for k in keys)
              for s in ("ported", "ignored", "total")),
        ))
    folder_sections = "\n".join(sections)

    template = TEMPLATE_PATH.read_text()
    commits_html = " &middot; ".join(
        f'<a href="{REPOS[rid].commit_url(sha)}">{rid}@{sha[:12]}</a>'
        for rid, sha in sorted(report.rocq_commits.items())
        if rid in REPOS
    )
    replacements = {
        "rocq_commits_html": commits_html,
        "lean_rev_html": (
            f'<a href="{GITHUB_WEB_BASE}/commit/{report.lean_rev}">{report.lean_rev[:12]}</a>'
            if len(report.lean_rev) >= 40
            else report.lean_rev
        ),
        "total": str(total),
        "ported": str(ported),
        "ignored": str(ignored),
        "missing": str(report.count("missing")),
        "stale": str(report.count("stale_alias")),
        "pct": f"{pct:.1f}",
        "pct_ported": f"{pct_ported:.2f}",
        "pct_ignored": f"{pct_ignored:.2f}",
        "folder_sections": folder_sections,
        "stale_section": _render_stale_section(stale_entries),
    }
    html = template
    for key, value in replacements.items():
        html = html.replace("{{" + key + "}}", value)

    with open(path, "w") as f:
        f.write(html)
    log(f"Wrote HTML report to {path}")


# ============================================================================
# Main
# ============================================================================

FORMATTERS = {
    "stale": lambda report, args: output_stale(
        report, out=open(args.output, "w") if args.output else sys.stdout
    ),
    "csv": lambda report, args: output_csv(report, args.output or "-"),
    "html": lambda report, args: output_html(report, args.output or "report.html"),
}

CONFIG_QUERIES = {
    "commit-api-url": lambda repo_id: REPOS[repo_id].commit_api_url("master") if repo_id in REPOS else "",
}


def main():
    parser = argparse.ArgumentParser(description="Iris-Lean porting completeness checker")
    parser.add_argument("--print", choices=CONFIG_QUERIES, dest="print_key",
                        help="Print a value from the porting config and exit")
    parser.add_argument("--repo", default="iris", help="Repo id for --print queries")
    parser.add_argument("--format", choices=FORMATTERS, default="stale")
    parser.add_argument("--output", "-o", help="Output file path")
    parser.add_argument("--rocq-commit", action="append", default=[], metavar="REPO_ID=SHA",
                        help="Override a repo's pinned commit, e.g. lambda-rust=abcdef...")
    parser.add_argument("--no-build", action="store_true",
                        help="Skip running lake exe dumpPortingData")
    parser.add_argument("--lean-rev", default="Local",
                        help="Iris-Lean revision label (default: Local)")
    parser.add_argument("--cache-dir", default=str(LEAN_PKG_DIR / ".lake/iris-rocq-cache"))
    parser.add_argument("--lean-json", default=str(LEAN_PKG_DIR / ".lake/porting_data.json"))
    args = parser.parse_args()

    if args.print_key:
        print(CONFIG_QUERIES[args.print_key](args.repo))
        return

    if not args.no_build:
        run_lake_dump(args.lean_json)
    elif not os.path.exists(args.lean_json):
        log(f"Error: {args.lean_json} not found. Run without --no-build first.")
        sys.exit(1)
    lean = load_lean_data(args.lean_json)
    log(f"Loaded {len(lean.aliases)} aliases, {len(lean.ignores)} ignores, "
        f"{len(lean.ignored_files)} ignored files, and {len(lean.concepts)} concepts from Lean")

    overrides = dict(kv.split("=", 1) for kv in args.rocq_commit)
    rocq_defs, resolved_commits = download_all(overrides, Path(args.cache_dir))

    report = compute_report(rocq_defs, lean.aliases, lean.ignores, lean.ignored_files,
                            lean.concepts, resolved_commits, args.lean_rev)
    FORMATTERS[args.format](report, args)


if __name__ == "__main__":
    main()
