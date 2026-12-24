#!/usr/bin/env python3
"""
Dual-solver SAT reproducer for Erdos Problem #187 (requires python-sat):
Independently verifies all 13 UNSAT results (7 L(d)<=5 frontier refutations,
4 automatic-upgrade lemmas, and 2 rigidity lemmas) with BOTH CaDiCaL 1.9.5 and Glucose4.
"""

import json
import os
import time
from pysat.solvers import Cadical195, Glucose4

BASE_DIR = os.path.dirname(os.path.abspath(__file__))


def build_L_map(a, b, e):
    return {d: (2 if d <= a else (3 if d <= b else 5)) for d in range(1, e + 1)}


def build_cnf(N, L_of, sym_break=True):
    cls = [[1]] if sym_break else []
    for d, L in L_of.items():
        k = L + 1
        for st in range(1, N - (k - 1) * d + 1):
            aps = [st + i * d for i in range(k)]
            cls.append(aps)
            cls.append([-x for x in aps])
    return cls


def check_dual_unsat(label, cls):
    times = {}
    for name, solver_cls in [("CaDiCaL195", Cadical195), ("Glucose4", Glucose4)]:
        s = solver_cls()
        for c in cls:
            s.add_clause(c)
        t0 = time.time()
        sat = s.solve()
        dt = time.time() - t0
        s.delete()
        assert not sat, f"{name} returned SAT on {label}!"
        times[name] = dt
    print(f"  DUAL UNSAT {label}: CaDiCaL195={times['CaDiCaL195']:.4f}s, Glucose4={times['Glucose4']:.4f}s")


def main():
    t0 = time.time()
    with open(os.path.join(BASE_DIR, "constants.json")) as f:
        data = json.load(f)

    print("=== Dual-Solver Verification (CaDiCaL 1.9.5 + Glucose4) ===")
    for row in data["frontier_L5"]:
        a, b, e_bad = row["refuted_triple"]
        N = row["exact_min_unsat_N"]
        check_dual_unsat(f"frontier ({a},{b},{e_bad}) N*={N}", build_cnf(N, build_L_map(a, b, e_bad), True))

    for up in data["upgrades"]:
        b, d_f, R, N = up["b"], up["forced_d"], up["min_margin_R"], up["window_N"]
        cls = build_cnf(N, {d: 3 for d in range(1, b + 1)}, False)
        for i in range(4):
            cls.append([R + 1 + i * d_f])
        check_dual_unsat(f"upgrade b={b}=>L({d_f})<=3 N={N}", cls)

    # Paley-11 exhaustion on [1..31]
    qr11 = {1, 3, 4, 5, 9}
    P11 = sorted({
        tuple(star if (x - s) % 11 == 0 else (sig ^ (1 if (x - s) % 11 in qr11 else 0)) for x in range(11))
        for s in range(11) for sig in (0, 1) for star in (0, 1)
    })
    cls_p11 = build_cnf(31, {d: 3 for d in range(1, 8)}, False)
    for blk in P11:
        cls_p11.append([-(11 + i) if blk[i] == 1 else (11 + i) for i in range(11)])
    check_dual_unsat("rigidity b=7 Paley-11 exhaustion N=31", cls_p11)

    cls_a3 = build_cnf(20, {1: 2, 2: 2, 3: 2}, False)
    cls_a3.append([9, 13])
    cls_a3.append([-9, -13])
    check_dual_unsat("rigidity a=3 mod-4 N=20", cls_a3)

    print(f"\nALL 13 DUAL-SOLVER UNSAT CHECKS PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
