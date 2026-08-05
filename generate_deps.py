#!/usr/bin/env python3
import re
from pathlib import Path

REPO_ROOT = Path("/home/srghma/projects/iris-lean")


def strip_coq_comments(text: str) -> str:
    """Strips nested Coq comments (* ... *) from source text."""
    result = []
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        if text[i : i + 2] == "(*":
            depth += 1
            i += 2
        elif text[i : i + 2] == "*)" and depth > 0:
            depth -= 1
            i += 2
        elif depth == 0:
            result.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(result)


def to_pascal_case(name: str) -> str:
    """Converts snake_case or kebab-case to PascalCase."""
    parts = re.split(r"[-_]", name)
    return "".join(part.capitalize() for part in parts if part)


def sanitize_mermaid_id(name: str) -> str:
    """Sanitizes module name for valid Mermaid node ID."""
    return re.sub(r"[^\w]", "_", name)


def topological_sort(modules, deps_map):
    """Sorts modules topologically so dependencies appear before dependent modules."""
    mod_set = set(modules)
    deps = {m: set(deps_map.get(m, [])) & mod_set for m in modules}

    sorted_list = []
    remaining = set(modules)

    while remaining:
        ready = [m for m in remaining if len(deps[m]) == 0]

        if not ready:
            ready = [min(remaining, key=lambda m: len(deps[m]))]

        ready.sort()

        for m in ready:
            sorted_list.append(m)
            remaining.remove(m)
            for rem in remaining:
                deps[rem].discard(m)

    return sorted_list


def resolve_import(prefix, mod, current_module, current_package, lower_to_actual_module):
    """Universal resolver for Coq imports across all packages."""
    mod_pascal = to_pascal_case(mod)
    target_package = None
    subdomain = None

    if prefix:
        prefix_clean = prefix.strip()
        parts = prefix_clean.split(".")

        if parts[0] == "lrust":
            if len(parts) >= 2 and parts[1] == "lifetime":
                target_package = "LambdaRustLifetimeLogic"
                subdomain = parts[2:]
            elif len(parts) >= 2 and parts[1] == "lang":
                target_package = "LambdaRust"
                subdomain = ["Lang"] + [to_pascal_case(p) for p in parts[2:]]
            elif len(parts) >= 2 and parts[1] == "typing":
                target_package = "LambdaRust"
                subdomain = ["Typing"] + [to_pascal_case(p) for p in parts[2:]]
        elif parts[0] in ["actris", "linear_actris", "linking_actris", "mini_actris", "multris"]:
            target_package = "Actris"
            subdomain = [to_pascal_case(p) for p in parts]
        elif parts[0] == "iron":
            target_package = "Iron"
            subdomain = [to_pascal_case(p) for p in parts[1:]]
        elif parts[0] in ["refinedc", "caesium", "lithium", "typing"]:
            target_package = "RefinedC"
            subdomain = [to_pascal_case(p) for p in (parts[1:] if parts[0] == "refinedc" else parts)]
        elif parts[0] in ["simuliris", "simulang", "simulation", "stacked_borrows", "tree_borrows"]:
            target_package = "Simuliris"
            subdomain = [to_pascal_case(p) for p in (parts[1:] if parts[0] == "simuliris" else parts)]
        else:
            return f"{prefix_clean}.{mod}", False
    else:
        target_package = current_package

    # Attempt 1: Try exact path constructed with subdomain
    if target_package and prefix:
        if subdomain:
            candidate = ".".join([target_package] + subdomain + [mod_pascal])
        else:
            candidate = f"{target_package}.{mod_pascal}"

        if candidate.lower() in lower_to_actual_module:
            return lower_to_actual_module[candidate.lower()], True

    # Attempt 2: Search for module ending with .ModPascal in target package
    if target_package:
        candidates = []
        for m_low, m_act in lower_to_actual_module.items():
            if m_act.startswith(target_package) and (
                m_low.endswith(f".{mod_pascal.lower()}")
                or m_low == f"{target_package.lower()}.{mod_pascal.lower()}"
            ):
                candidates.append(m_act)

        if len(candidates) == 1:
            return candidates[0], True
        elif len(candidates) > 1:
            if subdomain:
                sub_str = ".".join([to_pascal_case(s) for s in subdomain]).lower()
                for cand in candidates:
                    if sub_str in cand.lower():
                        return cand, True

            curr_parent = ".".join(current_module.split(".")[:-1]).lower()
            for cand in candidates:
                if cand.lower().startswith(curr_parent):
                    return cand, True

            return candidates[0], True

    full_name = f"{prefix}.{mod}" if prefix else mod
    return full_name, False


def main():
    packages = [
        "LambdaRustLifetimeLogic",
        "LambdaRust",
        "Actris",
        "Iron",
        "RefinedC",
        "Simuliris",
    ]

    all_modules = {}
    lower_to_actual_module = {}

    # 1. Discover Lean modules across all packages
    for pkg in packages:
        pkg_dir = REPO_ROOT / pkg / pkg
        if not pkg_dir.exists():
            continue

        for lean_file in pkg_dir.rglob("*.lean"):
            rel_path = lean_file.relative_to(pkg_dir)
            module_parts = [pkg] + list(rel_path.parts[:-1]) + [rel_path.stem]
            lean_module = ".".join(module_parts)

            all_modules[lean_module] = {
                "path": lean_file,
                "package": pkg,
                "rel_path": rel_path,
            }
            lower_to_actual_module[lean_module.lower()] = lean_module

    print(f"Discovered {len(all_modules)} Lean modules across {len(packages)} packages.")

    deps_all = {m: set() for m in all_modules}
    deps_internal = {m: set() for m in all_modules}

    import_regex = re.compile(
        r"(?:From\s+([\w\.]+)\s+)?Require\s+(?:Import\s+|Export\s+)?([^\.]+)\.",
        re.IGNORECASE,
    )

    # 2. Parse Coq imports in each file
    for lean_module, info in all_modules.items():
        content = info["path"].read_text(encoding="utf-8")
        clean_content = strip_coq_comments(content)

        for match in import_regex.finditer(clean_content):
            prefix = match.group(1)
            mods_str = match.group(2)
            mods = mods_str.strip().split()

            for mod in mods:
                mod = mod.strip()
                if not mod:
                    continue

                dep_name, is_internal = resolve_import(
                    prefix, mod, lean_module, info["package"], lower_to_actual_module
                )

                if dep_name and dep_name != lean_module:
                    deps_all[lean_module].add(dep_name)
                    if is_internal:
                        deps_internal[lean_module].add(dep_name)

    # 3. Generate text files, Mermaid graphs, and root .lean files
    for pkg in packages:
        pkg_modules = [
            m for m in all_modules if all_modules[m]["package"] == pkg
        ]
        if not pkg_modules:
            continue
        pkg_modules.sort()

        # Text file
        txt_file = REPO_ROOT / f"{pkg}-deps.txt"
        txt_lines = [f"{m} -> {', '.join(sorted(deps_all[m])) or '(none)'}" for m in pkg_modules]
        txt_file.write_text("\n".join(txt_lines) + "\n", encoding="utf-8")
        print(f"Created: {txt_file}")

        # Mermaid file (All)
        mmd_all_file = REPO_ROOT / f"{pkg}-deps-all.mmd"
        mmd_all_lines = ["graph TD"]
        for m in pkg_modules:
            m_id = sanitize_mermaid_id(m)
            for d in sorted(list(deps_all[m])):
                d_id = sanitize_mermaid_id(d)
                mmd_all_lines.append(f'    {m_id}["{m}"] --> {d_id}["{d}"]')
        mmd_all_file.write_text("\n".join(mmd_all_lines) + "\n", encoding="utf-8")
        print(f"Created: {mmd_all_file}")

        # Mermaid file (Internal)
        mmd_int_file = REPO_ROOT / f"{pkg}-deps-internal.mmd"
        mmd_int_lines = ["graph TD"]
        for m in pkg_modules:
            m_id = sanitize_mermaid_id(m)
            for d in sorted(list(deps_internal[m])):
                d_id = sanitize_mermaid_id(d)
                mmd_int_lines.append(f'    {m_id}["{m}"] --> {d_id}["{d}"]')
        mmd_int_file.write_text("\n".join(mmd_int_lines) + "\n", encoding="utf-8")
        print(f"Created: {mmd_int_file}")

        # Root Lean file
        toposorted = topological_sort(pkg_modules, deps_internal)
        root_lean_file = REPO_ROOT / pkg / f"{pkg}.lean"
        root_content = ["module", "prelude", ""] + [f"public import {m}" for m in toposorted]
        root_lean_file.write_text("\n".join(root_content) + "\n", encoding="utf-8")
        print(f"Populated: {root_lean_file} ({len(toposorted)} imports)")


if __name__ == "__main__":
    main()
