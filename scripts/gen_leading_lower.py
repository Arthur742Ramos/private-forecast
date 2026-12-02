"""Generate the instantiated linear facts used in the lower bounds of
PrivateForecast/LeadingExample.lean (Example 3.5).  Standard library only.

Usage: python3 scripts/gen_leading_lower.py [forward|reverse]

* forward: coupling `C : Coupling privateForecasts commonForecast`
* reverse: coupling `C : Coupling commonForecast privateForecasts`

The test functions themselves (`testValue`, `testRev`) were obtained from an LP dual,
symmetrized over swapping the players and flipping state and all signals.
"""
import sys

B = ["false", "true"]


def pair(a, b):
    return f"![{a}, {b}]"


def generate(mode):
    lines, names = [], []
    k = 0

    def add(prefix, text, simp=True):
        nonlocal k
        k += 1
        lines.append(f"  have {prefix}{k} := {text}")
        if simp:
            names.append(f"{prefix}{k}")

    full = [pair(a, b) for a in B for b in B]
    diag = [pair(c, c) for c in B]
    src, tgt = (full, diag) if mode == "forward" else (diag, full)
    for th in B:
        for s in src:
            add("l", f"C.left {th} {s}")
    for th in B:
        for t in tgt:
            add("r", f"C.right {th} {t}")
    for th in B:
        for s in src:
            for t in tgt:
                add("n", f"C.nonneg {th} {s} {t}", simp=False)
    for g in ["g0", "g1"]:
        for r in B:
            add("m", f"({g} {r}).sum_one")
            for z in B:
                add("n", f"({g} {r}).nonneg {z}", simp=False)
    lines.append("  simp [sum_pair, privateForecasts, commonForecast, acc, off0, off1, mass] at "
                 + " ".join(names))
    return "\n".join(lines)


if __name__ == "__main__":
    print(generate(sys.argv[1] if len(sys.argv) > 1 else "forward"))
