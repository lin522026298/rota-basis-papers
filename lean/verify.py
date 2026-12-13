"""Audit the paper endpoints (Python 3.10+, Lean and Lake on PATH)."""
from __future__ import annotations
import argparse
import collections
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
def manifest():
    paths = [ROOT / n for n in ("lean-toolchain", "lake-manifest.json", "lakefile.lean",
                                  "verify.py", "RotaSeries.lean")]
    paths.extend((ROOT / "RotaSeries").rglob("*.lean"))
    return {p.relative_to(ROOT).as_posix():sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            for p in sorted(paths)}

def audit(log):
    targets = re.findall(r"^#print axioms (\S+)", (ROOT / "RotaSeries/Audit.lean").read_text(
        encoding="utf-8"), re.M)
    if len(set(targets)) != len(targets) or not targets:
        raise RuntimeError("Empty or duplicate audit list")
    records = {}
    for name, deps in re.findall(r"'(RotaSeries\.[^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
        used = {a.strip() for a in deps.split(",") if a.strip()}
        if used - ALLOWED:
            raise RuntimeError(f"Unapproved axiom dependency: {name}, {used-ALLOWED}")
        records[name] = sorted(used)
    if bad := sorted(set(targets) - records.keys()):
        raise RuntimeError(f"Missing axiom reports: {bad}")
    if re.search(r"declaration uses .sorry.|sorryAx", log):
        raise RuntimeError("Unfinished proof detected")
    counts = collections.Counter(t.split(".")[1] for t in targets)
    if set(counts) != {f"P{i:02d}" for i in range(1, 12)}:
        raise RuntimeError("Expected audited targets for papers 01 to 11")
    print(f"{len(targets)} checked declarations. " + ", ".join(f"{i}={counts[i]}" for i in sorted(counts)))
    return {"counts":dict(sorted(counts.items())), "axioms":{n:records[n] for n in sorted(targets)},
            "sha256_lf":manifest()}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="Write dependency lists and source digests as JSON")
    args = parser.parse_args()
    before = manifest()
    p = subprocess.run(["lake", "build", "RotaSeries.Audit"], cwd=ROOT, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if p.returncode:
        sys.stdout.write(p.stdout)
        raise SystemExit(p.returncode)
    if before != manifest():
        raise RuntimeError("Source changed while building")
    report = audit(p.stdout)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
if __name__ == "__main__":
    main()
