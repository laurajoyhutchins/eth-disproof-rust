"""Independent reference-only qualification. Never imported by a production counter."""
from __future__ import annotations

import argparse
import importlib.util
import itertools
import json
import random
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

MANIFEST = Path(__file__).with_name("community-sources.json")
CONFIG = (2, 2, 2)
# Deliberately small: both upstream programs use expensive auxiliary matrices.
# Each case has at least one ambient variable; all clauses have distinct variables.
CASES = (
    ("unit", 1, ((1,),)),
    ("negative-unit", 1, ((-1,),)),
    ("unused", 3, ((1,),)),
    ("contradiction", 2, ((1,), (-1,))),
    ("two-clauses", 3, ((1, -2), (-1, 3))),
    ("three-clause", 3, ((1, 2, -3),)),
    ("xor", 2, ((1, 2), (-1, -2))),
    ("empty-formula", 3, ()),
    ("empty-clause", 2, ((),)),
    ("duplicate-clauses", 3, ((1, -2), (1, -2))),
)

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def checkout(root, spec):
    dst = root / spec["id"]
    require(not dst.exists(), f"refusing preexisting checkout: {dst}")
    subprocess.run(["git", "init", "-q", str(dst)], check=True)
    subprocess.run(["git", "-C", str(dst), "fetch", "--depth=1",
                    spec["repository"] + ".git", spec["revision"]], check=True)
    subprocess.run(["git", "-C", str(dst), "checkout", "--detach", "FETCH_HEAD"], check=True)
    actual = subprocess.check_output(["git", "-C", str(dst), "rev-parse", "HEAD"], text=True).strip()
    require(actual == spec["revision"], f"unexpected revision {actual}")
    return dst

def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def reference_count(n, clauses):
    # Small-case oracle only. Declared unused variables count.
    return sum(all(any(bits[abs(lit) - 1] == (lit > 0) for lit in clause)
                   for clause in clauses)
               for bits in itertools.product((False, True), repeat=n))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--receipt", required=True, type=Path)
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    manifest = json.loads(MANIFEST.read_text())
    sources = {s["id"]: s for s in manifest["sources"]}
    zeng = checkout(args.work, sources["zeng"])
    tuzun = checkout(args.work, sources["tuzun"])
    sys.path.insert(0, str(zeng / "eth" / "impl"))
    from pipeline import interpolation_count
    t = load(tuzun / sources["tuzun"]["entry"], "tuzun_mechanism")
    r, Q, R = CONFIG
    random.seed(2026)
    aux = t.build_auxiliary(r, Q, R)
    results = []
    for name, n, clauses in CASES:
        expected = reference_count(n, clauses)
        # Signed DIMACS literals -> zero-based (variable, polarity).
        translated = [[(abs(lit) - 1, lit > 0) for lit in clause] for clause in clauses]
        z = interpolation_count(n, list(clauses), r=r, Q=Q, R=R,
                                check_direct=True, check_sep_pairs=4,
                                rng=random.Random(2026))
        require(int(z["H0"]) == expected, f"{name}: modular interpolation mismatch")
        if "trivial" not in z:
            require(z["direct_match"] and z["sep_match"], f"{name}: Taylor/separation mismatch")
            require(z["sep_checked"] > 0, f"{name}: no separation checks")
        tr = t.end_to_end(aux, r, Q, R, n, translated, 2026)
        recovered = Fraction(tr["recovered"])
        require(recovered == expected, f"{name}: rational interpolation mismatch")
        require(tr["count"] == expected, f"{name}: rational oracle disagreement")
        results.append({"case": name, "variables": n, "clauses": clauses,
                        "expected": expected, "zeng": int(z["H0"]),
                        "tuzun": str(recovered),
                        "zeng_trivial": z.get("trivial"),
                        "separation_checks": z.get("sep_checked", 0),
                        "rational_J": tr["J"], "modular_J": z.get("J")})
        print(name, expected, "OK", flush=True)
    # Distinct layouts and truncation bounds: only compare final counts across
    # providers, not unaligned intermediate jets.
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps({"status": "passed",
        "source_revisions": {i: sources[i]["revision"] for i in ("zeng", "tuzun")},
        "cases": results, "scope": "bounded empirical reference qualification only",
        "lean_correspondence": False, "complexity_claim": False}, indent=2) + "\n")

if __name__ == "__main__":
    main()
