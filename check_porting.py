#!/usr/bin/env python3
"""
Coq to Lean 4 Porting Status Tracker
Analyzes Coq (.v) files in .original/ and Lean (.lean) files in the workspace,
mapping Lean files to corresponding Coq source files, grouped by project.
"""

import os
import sys
import argparse
from pathlib import Path
from collections import defaultdict


class Colors:
    HEADER = '\033[95m'
    OKBLUE = '\033[94m'
    OKCYAN = '\033[96m'
    OKGREEN = '\033[92m'
    WARNING = '\033[93m'
    FAIL = '\033[91m'
    ENDC = '\033[0m'
    BOLD = '\033[1m'


def disable_colors():
    Colors.HEADER = ''
    Colors.OKBLUE = ''
    Colors.OKCYAN = ''
    Colors.OKGREEN = ''
    Colors.WARNING = ''
    Colors.FAIL = ''
    Colors.ENDC = ''
    Colors.BOLD = ''


TOP_LEVEL_PROJECTS = {"actris", "iris", "iron", "lambdarust", "refinedc", "simuliris"}

PROJECT_TOKENS = {
    "actris": "Actris",
    "linearactris": "Actris",
    "linkingactris": "Actris",
    "miniactris": "Actris",
    "multris": "Actris",
    "iris": "Iris",
    "irismath": "Iris",
    "irisheaplang": "Iris",
    "irisunstable": "Iris",
    "irisdeprecated": "Iris",
    "iron": "Iron",
    "lambdarust": "LambdaRust",
    "lambdarustlifetimelogic": "LambdaRust",
    "refinedc": "RefinedC",
    "refinedcgenerator": "RefinedC",
    "simuliris": "Simuliris",
}

GENERIC_STEMS = {
    "base", "defs", "lib", "proofmode", "tactics", "instances", "notation",
    "adequacy", "lang", "syntax", "semantics", "examples", "tests", "all",
    "model", "operators", "prelude", "helpers", "rules", "extra"
}

# ==============================================================================
# PACKAGE-SPECIFIC PATH RENAMES
# Maps normalized Lean relative path -> normalized Coq relative path.
# ==============================================================================

KNOWN_PATH_RENAMES = {
    "Iris": {
        "proofmode/instances": "proofmode/class_instances",
        "proofmode/instancescmra": "proofmode/class_instances_cmra",
        "proofmode/instancesembedding": "proofmode/class_instances_embedding",
        "proofmode/instancesframe": "proofmode/class_instances_frame",
        "proofmode/instancesinternaleq": "proofmode/class_instances_internal_eq",
        "proofmode/instanceslater": "proofmode/class_instances_later",
        "proofmode/instancesmake": "proofmode/class_instances_make",
        "proofmode/instancesplainly": "proofmode/class_instances_plainly",
        "proofmode/instancesupdates": "proofmode/class_instances_updates",
        "heaplang/instances": "iris_heap_lang/class_instances",
        "instances/lib/fupd": "base_logic/lib/fancy_updates",
        "instances/lib/fupdfromviewshift": "base_logic/lib/fancy_updates_from_vs",
        "instances/lib/cinvariants": "base_logic/lib/cancelable_invariants",
        "instances/lib/nainvariants": "base_logic/lib/na_invariants",
    },
    "Actris": {},
    "Iron": {},
    "LambdaRust": {},
    "RefinedC": {},
    "Simuliris": {},
}

# ==============================================================================
# MANUAL DIRECTORY MAPPINGS
# Maps Lean subdirectories directly to Coq subdirectories.
# ==============================================================================

DIRECTORY_MAPS = {
    "Iris": [
        ("Iris/Iris/HeapLang", ".original/iris/iris_heap_lang"),
        ("Iris/Iris/ProofMode", ".original/iris/iris/proofmode"),
        ("Iris/Iris/BI", ".original/iris/iris/bi"),
        ("Iris/Iris/BI", ".original/iris/iris/base_logic"),
        ("Iris/Iris/BI", ".original/iris/iris/si_logic"),
        ("Iris/Iris/Algebra", ".original/iris/iris/algebra"),
        ("Iris/Iris/Algebra", ".original/iris/iris/algebra/lib"),
        ("Iris/Iris/ProgramLogic", ".original/iris/iris/program_logic"),
        ("Iris/Iris/Instances", ".original/iris/iris/base_logic/lib"),
        ("Iris/Iris/Instances", ".original/iris/iris/proofmode"),
        ("Iris/Iris/Examples", ".original/iris/tests"),
        ("Iris/Iris/Tests", ".original/iris/tests"),
        ("Iris/Iris/Std", ".original/iris/iris/prelude"),
    ],
    "Actris": [
        ("Actris/Actris/Channel", ".original/actris/actris/channel"),
        ("Actris/Actris/Examples", ".original/actris/actris/examples"),
        ("Actris/Actris/LinearActris", ".original/actris/linear_actris"),
        ("Actris/Actris/LinkingActris", ".original/actris/linking_actris"),
        ("Actris/Actris/LogRel", ".original/actris/actris/logrel"),
        ("Actris/Actris/MiniActris", ".original/actris/mini_actris"),
        ("Actris/Actris/Multris", ".original/actris/multris"),
        ("Actris/Actris/Utils", ".original/actris/actris/utils"),
    ],
    "Iron": [
        ("Iron/Iron/Bi", ".original/iron/theories/bi"),
        ("Iron/Iron/HeapLang", ".original/iron/theories/heap_lang"),
        ("Iron/Iron/IronLogic", ".original/iron/theories/iron_logic"),
        ("Iron/Iron/ProofMode", ".original/iron/theories/proofmode"),
    ],
    "LambdaRust": [
        ("LambdaRust/LambdaRust/Lang", ".original/lambda-rust/lambda-rust/lang"),
        ("LambdaRust/LambdaRust/Typing", ".original/lambda-rust/lambda-rust/typing"),
        ("LambdaRustLifetimeLogic/LambdaRustLifetimeLogic", ".original/lambda-rust/lifetime"),
    ],
    "RefinedC": [
        ("RefinedC/RefinedC/Caesium", ".original/refinedc/theories/caesium"),
        ("RefinedC/RefinedC/Lithium", ".original/refinedc/theories/lithium"),
        ("RefinedC/RefinedC/Typing", ".original/refinedc/theories/typing"),
        ("RefinedCGenerator/examples", ".original/refinedc/examples"),
        ("RefinedCGenerator/linux", ".original/refinedc/linux"),
        ("RefinedCGenerator/tutorial", ".original/refinedc/tutorial"),
    ],
    "Simuliris": [
        ("Simuliris/Simuliris/BaseLogic", ".original/simuliris/theories/base_logic"),
        ("Simuliris/Simuliris/Logic", ".original/simuliris/theories/logic"),
        ("Simuliris/Simuliris/Playground", ".original/simuliris/theories/playground"),
        ("Simuliris/Simuliris/SimuLang", ".original/simuliris/theories/simulang"),
        ("Simuliris/Simuliris/Simulation", ".original/simuliris/theories/simulation"),
        ("Simuliris/Simuliris/StackedBorrows", ".original/simuliris/theories/stacked_borrows"),
        ("Simuliris/Simuliris/TreeBorrows", ".original/simuliris/theories/tree_borrows"),
    ],
}


# ==============================================================================
# SPECIAL COMPONENT COMPARISON FUNCTION
# ==============================================================================

def normalize_component(c: str) -> str:
    """
    Normalizes a directory or filename component for path comparison:
    - Removes .v or .lean extension if present (for filenames)
    - Downcases the string
    - Removes underscores '_' and hyphens '-'
    """
    if c.endswith(".v"):
        c = c[:-2]
    elif c.endswith(".lean"):
        c = c[:-5]
    return c.lower().replace("_", "").replace("-", "")


def eq_path_component(x: str, y: str) -> bool:
    """
    Compares two path components (directory names or file names).
    Removes _ and downcases before comparing (and strips .lean/.v extension for filenames).
    """
    return normalize_component(x) == normalize_component(y)


# Alias to handle typo gracefully if called directly
eq_path_compoenent = eq_path_component

# ==============================================================================
# COMPRESSED TREE RENDERER (GITHUB STYLE)
# ==============================================================================

class TrieNode:
    def __init__(self, name: str, is_file: bool = False):
        self.name = name
        self.is_file = is_file
        self.children = {}


def build_compressed_trie(paths: list[Path]) -> TrieNode:
    root = TrieNode("")
    for path in sorted(paths):
        curr = root
        parts = path.parts
        for i, part in enumerate(parts):
            is_file = (i == len(parts) - 1)
            if part not in curr.children:
                curr.children[part] = TrieNode(part, is_file=is_file)
            curr = curr.children[part]

    def compress(node: TrieNode):
        for child in list(node.children.values()):
            compress(child)

        # Merge single-child directory nodes with their child
        if node.name != "" and len(node.children) == 1:
            sole_child = list(node.children.values())[0]
            node.name = f"{node.name}/{sole_child.name}"
            node.is_file = sole_child.is_file
            node.children = sole_child.children

    compress(root)
    return root


def render_trie_node(node: TrieNode, prefix: str = "", is_last: bool = True, is_root: bool = True, icon: str = "") -> list[str]:
    lines = []

    if not is_root:
        branch = "└── " if is_last else "├── "
        slash = "/" if not node.is_file else ""
        lines.append(f"{prefix}{branch}{icon} {node.name}{slash}")

    child_prefix = prefix if is_root else prefix + ("    " if is_last else "│   ")

    sorted_children = sorted(
        node.children.values(),
        key=lambda c: (c.is_file, c.name.lower())
    )

    for i, child in enumerate(sorted_children):
        last_child = (i == len(sorted_children) - 1)
        lines.extend(render_trie_node(child, prefix=child_prefix, is_last=last_child, is_root=False, icon=icon))

    return lines


def print_compressed_path_tree(paths: list[Path], icon: str, color_code: str):
    """Render a list of paths as a compressed tree."""
    if not paths:
        return
    trie = build_compressed_trie(paths)
    lines = render_trie_node(trie, icon=icon)
    for line in lines:
        print(f"     {color_code}{line}{Colors.ENDC}")


# ==============================================================================
# PATH UTILITIES & PROJECT CLASSIFICATION
# ==============================================================================

def get_project_name(path: Path) -> str:
    """Identify top-level project using exact directory token matching."""
    for part in path.parts:
        raw_part = part.lower().replace("_", "").replace("-", "")
        if raw_part in PROJECT_TOKENS:
            return PROJECT_TOKENS[raw_part]
    return "Other"


def normalize_path_parts(path: Path) -> list[str]:
    """Convert path parts to normalized token list."""
    parts = [normalize_component(p) for p in path.parts]
    filtered = []
    for p in parts:
        if p in ("original", "theories"):
            continue
        filtered.append(p)

    while len(filtered) > 1 and filtered[0] in TOP_LEVEL_PROJECTS:
        filtered.pop(0)

    return filtered


def path_to_key(path: Path) -> str:
    """Normalized path string used for key matching."""
    return "/".join(normalize_path_parts(path))


def get_clean_components(path: Path) -> list[str]:
    """Extract path parts, ignoring root noise directories like '.original' or 'theories'."""
    filtered = []
    for part in path.parts:
        if part in (".original", "theories"):
            continue
        filtered.append(part)

    result = []
    for part in filtered:
        if (
            result
            and eq_path_component(result[-1], part)
            and normalize_component(part) in TOP_LEVEL_PROJECTS
        ):
            continue
        result.append(part)

    return result


def compare_path_components(path1: Path, path2: Path) -> tuple[int, bool]:
    """
    Compares two paths component-by-component from right to left using eq_path_component.
    Returns (num_matching_suffix_components, exact_full_match).
    """
    comps1 = get_clean_components(path1)
    comps2 = get_clean_components(path2)

    matching_suffix_count = 0
    min_len = min(len(comps1), len(comps2))

    for i in range(1, min_len + 1):
        if eq_path_component(comps1[-i], comps2[-i]):
            matching_suffix_count += 1
        else:
            break

    exact_match = (
        len(comps1) == len(comps2)
        and matching_suffix_count == len(comps1)
    )

    return matching_suffix_count, exact_match


def render_progress_bar(completed: int, total: int, width: int = 25) -> str:
    """Visual progress bar."""
    if total == 0:
        pct = 100.0
        filled = width
    else:
        pct = (completed / total) * 100.0
        filled = int(width * completed // total)
    bar = "█" * filled + "░" * (width - filled)
    return f"[{bar}] {pct:5.1f}% ({completed}/{total})"


def is_path_relative_to(path: Path, prefix: Path) -> bool:
    """Check if path is relative to prefix."""
    try:
        path.relative_to(prefix)
        return True
    except ValueError:
        return False


def main():
    parser = argparse.ArgumentParser(description="Analyze Coq to Lean 4 porting status.")
    parser.add_argument("--root", type=str, default=".", help="Root directory of the workspace")
    parser.add_argument("--no-color", action="store_true", help="Disable ANSI colors")
    parser.add_argument("-v", "--verbose", action="store_true", help="Show all matched pairs")
    parser.add_argument("--project", type=str, help="Filter by specific project (e.g., RefinedC, Iris)")

    args = parser.parse_args()

    if args.no_color or not sys.stdout.isatty():
        disable_colors()

    root_dir = Path(args.root).resolve()

    coq_files = []
    lean_files = []

    for path in root_dir.rglob("*"):
        if not path.is_file():
            continue

        parts = path.parts
        # Skip hidden directories, lake cache, build dirs
        if any(p.startswith(".") and p != ".original" for p in parts):
            continue
        if ".lake" in parts or "_build" in parts:
            continue

        rel_path = path.relative_to(root_dir)
        if path.suffix == ".v":
            coq_files.append(rel_path)
        elif path.suffix == ".lean":
            lean_files.append(rel_path)

    # Group by project
    coq_by_proj = defaultdict(list)
    lean_by_proj = defaultdict(list)

    for f in coq_files:
        coq_by_proj[get_project_name(f)].append(f)

    for f in lean_files:
        lean_by_proj[get_project_name(f)].append(f)

    all_projects = sorted(list(set(coq_by_proj.keys()) | set(lean_by_proj.keys())))
    if args.project:
        all_projects = [p for p in all_projects if p.lower() == args.project.lower()]

    print(f"\n{Colors.BOLD}{Colors.HEADER}========================================================================{Colors.ENDC}")
    print(f"{Colors.BOLD}{Colors.HEADER} 🚀 COQ TO LEAN 4 PORTING STATUS REPORT{Colors.ENDC}")
    print(f"{Colors.BOLD}{Colors.HEADER}========================================================================{Colors.ENDC}\n")

    total_coq_all = 0
    total_lean_all = 0
    total_matched_all = 0
    total_unmatched_lean_all = 0
    total_unmatched_coq_all = 0

    for proj in all_projects:
        proj_coq = coq_by_proj[proj]
        proj_lean = lean_by_proj[proj]

        matched_pairs = []
        unmatched_lean = set(proj_lean)
        unmatched_coq = set(proj_coq)

        # Pass 0: Package-Specific Exact Path Renames
        renames = KNOWN_PATH_RENAMES.get(proj, {})
        if renames:
            for l_file in list(unmatched_lean):
                l_key = path_to_key(l_file)
                if l_key in renames:
                    target_coq_key = renames[l_key]
                    best_coq = None
                    for c_file in list(unmatched_coq):
                        if path_to_key(c_file) == target_coq_key:
                            best_coq = c_file
                            break
                    if best_coq:
                        matched_pairs.append((l_file, best_coq))
                        unmatched_lean.remove(l_file)
                        unmatched_coq.remove(best_coq)

        # Pass 1: Explicit Directory Mapping Matching
        mappings = DIRECTORY_MAPS.get(proj, [])
        for l_dir_str, c_dir_str in mappings:
            l_prefix = Path(l_dir_str)
            c_prefix = Path(c_dir_str)

            for l_file in list(unmatched_lean):
                if not is_path_relative_to(l_file, l_prefix):
                    continue

                l_rel = l_file.relative_to(l_prefix)

                for c_file in list(unmatched_coq):
                    if not is_path_relative_to(c_file, c_prefix):
                        continue

                    c_rel = c_file.relative_to(c_prefix)

                    if len(l_rel.parts) == len(c_rel.parts):
                        if all(eq_path_component(c_part, l_part) for c_part, l_part in zip(c_rel.parts, l_rel.parts)):
                            matched_pairs.append((l_file, c_file))
                            unmatched_lean.remove(l_file)
                            unmatched_coq.remove(c_file)
                            break

        # Pass 2: General Path Component Match (Right-to-Left Suffix Match)
        for l_file in list(unmatched_lean):
            best_coq = None
            max_matching = 0

            for c_file in list(unmatched_coq):
                suffix_match_count, exact_match = compare_path_components(c_file, l_file)
                if exact_match:
                    best_coq = c_file
                    break
                elif suffix_match_count >= 2 and suffix_match_count > max_matching:
                    best_coq = c_file
                    max_matching = suffix_match_count

            if best_coq:
                matched_pairs.append((l_file, best_coq))
                unmatched_lean.remove(l_file)
                unmatched_coq.remove(best_coq)

        # Pass 3: Filename Match via eq_path_component (Unique non-generic stem match)
        for l_file in list(unmatched_lean):
            l_stem = normalize_component(l_file.name)
            if not l_stem or l_stem in GENERIC_STEMS:
                continue

            candidates = [
                c for c in unmatched_coq
                if eq_path_component(c.name, l_file.name)
            ]
            if len(candidates) == 1:
                c_file = candidates[0]
                matched_pairs.append((l_file, c_file))
                unmatched_lean.remove(l_file)
                unmatched_coq.remove(c_file)

        n_coq = len(proj_coq)
        n_lean = len(proj_lean)
        n_matched = len(matched_pairs)

        total_coq_all += n_coq
        total_lean_all += n_lean
        total_matched_all += n_matched
        total_unmatched_lean_all += len(unmatched_lean)
        total_unmatched_coq_all += len(unmatched_coq)

        progress = render_progress_bar(n_matched, n_coq)
        print(f"{Colors.BOLD}📦 Project: {Colors.OKBLUE}{proj}{Colors.ENDC}")
        print(f"   Progress:  {Colors.OKGREEN}{progress}{Colors.ENDC}")
        print(f"   Coq (.v): {n_coq}  |  Lean (.lean): {n_lean}  |  Matched: {n_matched}\n")

        if args.verbose and matched_pairs:
            print(f"   {Colors.BOLD}Matched Port Files:{Colors.ENDC}")
            for l_file, c_file in sorted(matched_pairs):
                print(f"     ✅ {Colors.OKGREEN}{l_file}{Colors.ENDC} ⟷ {Colors.OKCYAN}{c_file}{Colors.ENDC}")
            print()

        if unmatched_lean:
            print(f"   {Colors.BOLD}⚠️  Lean files with NO corresponding Coq file ({len(unmatched_lean)}):{Colors.ENDC}")
            print_compressed_path_tree(list(unmatched_lean), icon="⚠️ ", color_code=Colors.WARNING)
            print()

        if unmatched_coq:
            print(f"   {Colors.BOLD}❌ Coq files remaining to port ({len(unmatched_coq)}):{Colors.ENDC}")
            print_compressed_path_tree(list(unmatched_coq), icon="❌", color_code=Colors.FAIL)
            print()

        print("-" * 72)

    # Global Summary
    print(f"\n{Colors.BOLD}{Colors.HEADER}========================================================================{Colors.ENDC}")
    print(f"{Colors.BOLD}{Colors.HEADER} 📊 OVERALL PORTING SUMMARY{Colors.ENDC}")
    print(f"{Colors.BOLD}{Colors.HEADER}========================================================================{Colors.ENDC}")
    overall_progress = render_progress_bar(total_matched_all, total_coq_all, width=30)
    print(f" Overall Completion:              {Colors.OKGREEN}{overall_progress}{Colors.ENDC}")
    print(f" Total Coq (.v) files:            {Colors.BOLD}{total_coq_all}{Colors.ENDC}")
    print(f" Total Lean (.lean) files:        {Colors.BOLD}{total_lean_all}{Colors.ENDC}")
    print(f" Successfully Matched:            {Colors.OKGREEN}{total_matched_all}{Colors.ENDC}")
    print(f" Coq files left to port:          {Colors.FAIL}{total_unmatched_coq_all}{Colors.ENDC}")
    print(f" Lean files without Coq source:   {Colors.WARNING}{total_unmatched_lean_all}{Colors.ENDC}")
    print(f"{Colors.BOLD}{Colors.HEADER}========================================================================{Colors.ENDC}\n")


if __name__ == "__main__":
    main()
