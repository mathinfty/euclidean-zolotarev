"""Compile the proof and replay its declarations in a fresh environment."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
PKGS = LEAN / ".lake" / "packages"
MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'(.+?)' depends on axioms: \[([^\]]*)\]", re.M)


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def run(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf8")
    check(result.returncode == 0, result.stdout or f"Failed to run {args[0]}")
    return result.stdout.strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dependencies():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    version = run(["lake", "env", "lean", "--version"], LEAN, env)
    check("version 4.24.0," in version and "797c613" in version, version)
    print(version)
    manifest = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf8"))
    packages = {p["name"]: p["rev"] for p in manifest["packages"]}
    check(packages.get("mathlib") == MATHLIB, "Unexpected Mathlib revision")
    for name, rev in sorted(packages.items()):
        path = PKGS / name
        actual = run(["git", "rev-parse", "HEAD"], path, env)
        check(actual == rev, f"Unexpected revision for {name}")
        dirty = run(["git", "status", "--porcelain", "--untracked-files=no"], path, env)
        check(not dirty, f"Tracked changes in {name}\n{dirty}")
        print(f"{name} {rev}")
    path = run(["lake", "env", "printenv", "LEAN_PATH"], LEAN, env)
    return env, [str((LEAN / item).resolve()) for item in path.split(os.pathsep) if item]


def verify_module(source, folder, env, opts, reports):
    name = source.stem
    original = source.read_text(encoding="utf8")
    expected = re.findall(r"^#print axioms (\S+)", original, re.M)
    check(len(set(expected)) == len(expected) == reports, f"Report count in {name}")
    check(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by|"
                        r"extern|partial)\b", original), f"Unexpected token in {name}")
    imports = re.findall(r"^import (\S+)", original, re.M)
    check(imports and all(i.startswith("Mathlib.") for i in imports),
          "Expected only Mathlib imports")
    shutil.copyfile(source, folder / source.name)
    print(f"\n{name}.lean SHA256 {digest(source)}", flush=True)
    result = run(["lean", *opts, "-o", name+".olean", source.name], folder, env)
    check(not REPORT.sub("", result).strip(), f"Unexpected compiler output\n{result}")
    found = REPORT.findall(result)
    check(sorted(key for key, _ in found) == sorted(expected), "Missing axiom reports")
    for key, axioms in found:
        check({x.strip() for x in axioms.split(",")} <= ALLOWED, f"Unexpected axioms for {key}")
    print(f"Named axiom checks: {len(found)}")
    print(result)
    replay = run(["lean", *opts, "--run", "Replay.lean", name+".olean"], folder, env)
    check(replay.endswith("PASS"), replay)
    print(replay, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    check(args.jobs >= 1, "Expected at least one worker")
    env, paths = dependencies()
    opts = [f"-j{args.jobs}", "-t0", "-DwarningAsError=true"]
    print("Lean flags", " ".join(opts))
    replay = ROOT / "check" / "Replay.lean"
    print("Replay.lean SHA256", digest(replay))
    with tempfile.TemporaryDirectory(prefix="quadratic-range-") as temp:
        folder = Path(temp).resolve()
        shutil.copyfile(replay, folder / "Replay.lean")
        env["LEAN_PATH"] = os.pathsep.join([str(folder), *paths])
        env["PATH"] = str(Path(run(["lake", "env", "lean", "--print-prefix"], LEAN, env))
                          / "bin") + os.pathsep + env["PATH"]
        verify_module(LEAN / "EuclideanRange.lean", folder, env, opts, 19)
    print("\nCompilation and kernel replay passed.")


if __name__ == "__main__":
    main()
