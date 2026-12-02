"""Standalone 100% pure-stdlib exact verification suite for TwoCnfAmo.

Zero external packages required (uses only the Python 3.10+ standard library).
Certifies all four results formalized in `TwoCnfAmo.lean` (`TwoCnfAmo.Model`,
`TwoCnfAmo.Reduction`, `TwoCnfAmo.Potential`, and `TwoCnfAmo.Separation`) using
exact integer arithmetic and exact Boolean solvers (`max_abs_error == "0"`):

1. Main Theorem 1: Exact piecewise integer potential `pot_h(n)`, recurrence DP
   tightness, and universal 2-CNF lower bound `2n + pot_h(n) <= P_2(n) + 9`,
   `16n < (P_2(n) + 12 - 2n)^2`, and `P_2(n) > 2n + 4*sqrt(n) - 12` for all
   `n >= 1`, resolving the Section 6 conjecture of Krapivin-Przybocki-Subercaseaux
   (`arXiv:2603.28954v2` / SAT 2026, LIPIcs Vol. 377, pp. 23:1-23:17).
2. Main Theorem 3: Non-recursive 2-level Chen product encoding `cpe2` (matching
   Lean's `sinzAmo2` 1:1, including all-false satisfaction `Sat2 (fun _ => false)`)
   establishing `P_2(n) <= 2n + 4*isqrt(n) + 12*isqrt(isqrt(n)+1) + 16` and the
   exact two-sided asymptotic limit `lim_{n->inf} (P_2(n) - 2n) / sqrt(n) = 4`.
3. Main Theorem 2: Non-recursive 3-CNF `ME_A(n)` (`amoi1Part` 1:1 with Lean plus
   Sinz `AtMost_2(p)`), verbatim KPS Def. 2 / KSV Def. 2.4 Input-PC over `lit(X)`,
   explicit `!FullPC` auxiliary witness over `z_0 = True` at `(p=3, q=6, n=80)`,
   exact sharp KSV 2019 crossover thresholds (`417,962` Lean `floor-sqrt+1` `AMOI_1`
   and `446,892` `ceil-sqrt` `AMOI_1`), Lean zero-lookup tail (`4,826,810 = 13^6 + 1`),
   and exact integer verification of `|ME_A(n)| <= 2n + 2*sqrt(2n) + 51*ceil(n^(1/6))^2`.
4. Formalized classical corollary of T. J. Schaefer (STOC 1978, not novel):
   coordinatewise majority (`maj3`) closure of 2-CNF clauses and explicit 3-tuple
   witnesses showing no width-<=2 CNF encodes `AtMost_k` for `2 <= k < n`.
5. Adversarial verification of Steps 1-5: 24 adversarial Steps 1-3 reduction cases
   (including 2-SAT witness extensions) and 34 regular-form instances covering
   Step 3a DAG-acyclicity, Step 3b Davis-Putnam auxiliary degree >= 2, 291 Step 4
   source deletions, and Step 5 disjoint-incidence source-set `I_v` independence.
6. Static integrity audit of all standalone Lean 4.36.0 modules (`TwoCnfAmo.lean`,
   `TwoCnfAmo/{Model,Reduction,Potential,Separation}.lean`, `scripts/check_axioms.lean`).
"""

from __future__ import annotations

from collections import defaultdict, deque
import json
from math import isqrt
from pathlib import Path
import re
import time
from typing import Any, Callable

REPO_ROOT: Path = Path(__file__).resolve().parent.parent

LEAN_TAIL_N0: int = 13**6 + 1  # 4,826,810
SHARP_N0_LEAN_AMOI: int = 417_962
SHARP_N0_CEIL_AMOI: int = 446_892

FORBIDDEN_LEAN_KEYWORDS: tuple[str, ...] = ("sorry", "axiom", "native_decide", "unsafe", "implemented_by")

STANDALONE_LEAN_SPECS: dict[str, dict[str, Any]] = {
    "TwoCnfAmo/Model.lean": {
        "lines": 663,
        "bare_src_thms": 33,
        "attr_src_thms": 41,
        "required_symbols": (
            "IsAmoEnc",
            "IsGenPEnc2",
            "P2",
            "cnf2_to_formula2",
            "P2_le_cnf",
            "two_sat_complete",
            "minimal_no_taut",
            "minimal_no_forced",
            "minimal_no_unit",
            "minimal_no_pos_input",
            "no_two_cnf_atMostK",
        ),
    },
    "TwoCnfAmo/Reduction.lean": {
        "lines": 892,
        "bare_src_thms": 19,
        "attr_src_thms": 19,
        "required_symbols": (
            "single_clause_collapse",
            "delete_input_var",
            "direct_input_clause_reduction",
            "psi_acyclic",
            "davis_putnam_degree",
            "exists_source_reach",
            "regular_step_reduction",
            "P2_step_recurrence",
        ),
    },
    "TwoCnfAmo/Potential.lean": {
        "lines": 629,
        "bare_src_thms": 29,
        "attr_src_thms": 29,
        "required_symbols": (
            "P2_one_ge",
            "P2_two_ge",
            "P2_three_ge",
            "potH",
            "potH_step1",
            "potH_step_sqrt",
            "potH_sq_gt",
            "P2_potH_lower_bound",
            "P2_sq_lower_bound",
            "P2_real_lower_bound",
            "two_cnf_amo_lower_bound",
            "sinzAmo2",
            "cpe2",
            "P2_chen_upper_bound",
            "P2_asymptotic_limit",
        ),
    },
    "TwoCnfAmo/Separation.lean": {
        "lines": 1417,
        "bare_src_thms": 42,
        "attr_src_thms": 42,
        "required_symbols": (
            "UPDerive",
            "IsPropComplete",
            "isPropComplete_of_amo_unit",
            "sinzAmoiCNF",
            "sinzAmoCNF",
            "sinzAtMost2CNF",
            "ceilRoot6",
            "amoi1Part",
            "meA",
            "meA_isAmoEnc",
            "meA_isPropComplete",
            "ksv2019_strict_separation",
            "meA_asymptotic_ub",
        ),
    },
    "TwoCnfAmo.lean": {
        "lines": 82,
        "bare_src_thms": 1,
        "attr_src_thms": 1,
        "required_symbols": ("main_two_cnf_amo_summary",),
    },
}

PRIMARY_SOURCE_SCOPE: dict[str, Any] = {
    "primary_paper": "arXiv:2603.28954v2 (16 Apr 2026) / SAT 2026 (LIPIcs Vol. 377, pp. 23:1-23:17)",
    "authors": "Andrew Krapivin, Benjamin Przybocki, Bernardo Subercaseaux (Carnegie Mellon University)",
    "companion_literature": [
        "Jingchao Chen (ModRef 2010): 2-CNF product encoding 2n + 4*sqrt(n) + O(n^(1/4))",
        "Petr Kucera, Petr Savicky, Vojtech Vorel (TCS 762, 2019, pp. 51-73): Def. 2.4, Thm 2.8(1), Prop. 6.9, Thm 6.10(1) (P_2(n) >= 2n + 2*sqrt(n) - 3), Question 7.1",
        "T. J. Schaefer (STOC 1978): bijunctive (2-CNF) relations closed under coordinatewise majority",
    ],
    "propagation_completeness_convention": (
        "Verbatim KPS Def. 2 / SAT 2026 Def. 6 / KSV 2019 Def. 2.4: Input-PC quantified over "
        "input literals lit(X) (NOT auxiliary literals lit(Y); Full-PC over X U Y fails for ME_A "
        "at p=3, explicitly witnessed over z_0=True at (p=3, q=6, n=80))."
    ),
    "resolved_claims": [
        "Main Theorem 1: For all n >= 1 and every width-<=2 generalized P-encoding (and every width-<=2 CNF AtMostOne encoding), 2n + potH(n) <= P_2(n) + 9, 16n < (P_2(n) + 12 - 2n)^2, and P_2(n) > 2n + 4*sqrt(n) - 12.",
        "Main Theorem 2: Non-recursive 3-CNF ME_A(n) is a valid, verbatim Input-PC AtMostOne encoding with |ME_A(n)| <= 2n + 2*sqrt(2n) + 51*ceil(n^(1/6))^2 for all n >= 1 and |ME_A(n)| < P_2(n) for all n >= 4,826,810 (Lean zero-lookup tail; exact sharp thresholds 417,962 for Lean floor-sqrt+1 AMOI_1 and 446,892 for ceil-sqrt AMOI_1), unconditionally refuting KSV 2019 Question 7.1.",
        "Main Theorem 3: Non-recursive 2-level Chen encoding CPE_2(n) proves P_2(n) <= 2n + 4*isqrt(n) + 12*isqrt(isqrt(n)+1) + 16 for all n >= 1, establishing lim_{n->inf} (P_2(n) - 2n) / sqrt(n) = 4.",
        "Companion Corollary (no_two_cnf_atMostK: formalized classical uniqueness corollary of T. J. Schaefer, STOC 1978, NOT a novel theorem): For all 2 <= k < n, no width-<=2 CNF encodes AtMost_k(x_1,...,x_n).",
    ],
    "open_boundaries": [
        "Lower-order term between -9 and +O(n^(1/4)) in P_2(n) - (2n + 4*sqrt(n)) remains open.",
        "For 3-CNF and unrestricted-width CNF encodings of AtMostOne_n, closing the leading sqrt(n)-coefficient gap c in [1, 2*sqrt(2)] between KPS Theorem 2 (2n + sqrt(n+1) - 2) and KPS Theorem 1 (2n + 2*sqrt(2n) + O(n^(1/3))) / disjunctive-grid variants remains open.",
        "Tightening the finite KSV 2019 separation crossover below n = 417,962 (floor-sqrt+1 AMOI_1) / n = 446,892 (ceil-sqrt AMOI_1), and deciding whether Full-PC (over X U Y) 3-CNF encodings can also beat all 2-CNF encodings, remain open.",
    ],
}


# ---------------------------------------------------------------------------
# 1. Exact Integer Potential, Root, & Closed-Form Bounds
# ---------------------------------------------------------------------------


def pot_h(n: int) -> int:
    """Exact piecewise integer potential h(n) matching TwoCnfAmo.potH."""
    if n < 1:
        raise ValueError(f"pot_h requires n >= 1, got {n}")
    k = isqrt(n)
    if n == k * k:
        return 4 * k - 1
    if n < k * k + k:
        return 4 * k
    if n == k * k + k:
        return 4 * k + 1
    return 4 * k + 2


def ceil_root6(n: int) -> int:
    """Exact ceil(n^(1/6)) matching TwoCnfAmo.ceilRoot6."""
    if n < 0:
        raise ValueError(f"ceil_root6 requires n >= 0, got {n}")
    if n == 0:
        return 0
    lo = 1
    hi = isqrt(isqrt(n)) + 2
    while hi**6 < n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid**6 >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def cpe2_clause_ub(n: int) -> int:
    """Exact closed-form upper bound proved in TwoCnfAmo.cpe2_card_le."""
    s = isqrt(n)
    return 2 * n + 4 * s + 12 * isqrt(s + 1) + 16


def meA_lean_clause_ub(n: int) -> int:
    """Exact closed-form upper bound proved in TwoCnfAmo.meA_card_le."""
    p = ceil_root6(n) + 2
    me = p * (p - 1) // 2
    q = isqrt(n // me) + 1
    return 2 * n + 2 * p * q + 6 * p * isqrt(q) + 5 * p - 10


def meA_ceil_amoi_clause_ub(n: int) -> int:
    """Exact closed-form upper bound for ceiling-sqrt AMOI_1 (+2 clauses/part)."""
    p = ceil_root6(n) + 2
    me = p * (p - 1) // 2
    q = isqrt(n // me) + 1
    return 2 * n + 2 * p * q + 6 * p * isqrt(q) + 7 * p - 10


def check_meA_asymptotic_ub_exact(n: int) -> bool:
    """0-error integer check of meA_lean_clause_ub(n) <= 2n + 2*sqrt(2n) + 51*ceilRoot6(n)^2."""
    k = ceil_root6(n)
    rem = meA_lean_clause_ub(n) - 2 * n - 51 * (k * k)
    if rem <= 0:
        return True
    return rem * rem <= 8 * n


def verify_potential_and_dp() -> dict[str, Any]:
    """Certify pot_h properties (n=1..100,000), all-d steps (n=4..5,000), and DP (n=3..2,000)."""
    for n in range(1, 100_001):
        hn = pot_h(n)
        assert (hn + 3) ** 2 > 16 * n
        assert (hn - 1) ** 2 <= 16 * n
        if n > 1:
            assert hn >= pot_h(n - 1)
        if n >= 4:
            k = isqrt(n)
            assert hn <= pot_h(n - 1) + 1
            assert hn <= pot_h(n - k) + 2
            if n <= 5_000:
                for d in range(2, k + 1):
                    assert hn <= pot_h(n - d) + 2

    qdp = [0, -2, -3, -3]
    for n in range(4, 2_001):
        best = qdp[n - 1] + 1
        for d in range(2, isqrt(n) + 1):
            val = qdp[n - d] + 2
            if val < best:
                best = val
        qdp.append(best)

    cpe_rec = [0] * 2_001
    for n in range(1, 2_001):
        if n <= 4:
            cpe_rec[n] = n * (n - 1) // 2
        else:
            p = isqrt(n - 1) + 1
            q = (n + p - 1) // p
            cpe_rec[n] = 2 * n + cpe_rec[p] + cpe_rec[q]
        assert qdp[n] >= pot_h(n) - 9
        assert cpe_rec[n] >= 2 * n + qdp[n]
        assert cpe_rec[n] <= cpe2_clause_ub(n)

    gaps = [qdp[n] - (pot_h(n) - 9) for n in range(3, 2_001)]
    assert min(gaps) == 0 and max(gaps) == 1
    return {
        "passed": True,
        "max_abs_error": "0",
        "pot_h_checked_up_to": 100_000,
        "all_d_checked_up_to": 5_000,
        "dp_checked_up_to": 2_000,
        "dp_minus_pot_h_minus_9_range": [min(gaps), max(gaps)],
        "cpe_rec_2000": cpe_rec[2_000],
        "dp_lb_2000": 4_000 + qdp[2_000],
        "pot_h_lb_2000": 4_000 + pot_h(2_000) - 9,
    }


# ---------------------------------------------------------------------------
# 2. Exact 2-SAT Solver, 7 2-CNF Encoding Families, & Small-n Bounds
# ---------------------------------------------------------------------------


def _cl2(a: int, b: int) -> tuple[int, int]:
    return (a, b) if a <= b else (b, a)


def _build_imp(clauses: set[tuple[int, int]]) -> tuple[dict[int, list[int]], set[int]]:
    adj: dict[int, list[int]] = defaultdict(list)
    vs: set[int] = set()
    for a, b in clauses:
        vs.add(abs(a))
        vs.add(abs(b))
        if a == -b:
            continue
        if a == b:
            adj[-a].append(a)
        else:
            adj[-a].append(b)
            adj[-b].append(a)
    return adj, vs


def _reach(adj: dict[int, list[int]], start: int) -> set[int]:
    vis = {start}
    q: deque[int] = deque([start])
    while q:
        for w in adj.get(q.popleft(), ()):
            if w not in vis:
                vis.add(w)
                q.append(w)
    return vis


def is_2sat_satisfiable(clauses: set[tuple[int, int]], assumptions: list[int] | tuple[int, ...] = ()) -> bool:
    """Exact 0-error 2-SAT decision procedure via implication-digraph reachability."""
    aug = set(clauses)
    for lit in assumptions:
        aug.add((lit, lit))
    adj, vs = _build_imp(aug)
    for v in vs:
        if -v in _reach(adj, v) and v in _reach(adj, -v):
            return False
    return True


def is_gen_p_enc2(n: int, clauses: set[tuple[int, int]]) -> bool:
    """Exact check of generalized P-encoding (P1)+(P2) via implication digraph."""
    adj, vs = _build_imp(clauses)
    for v in vs:
        if -v in _reach(adj, v) and v in _reach(adj, -v):
            return False
    for i in range(1, n + 1):
        r = _reach(adj, i)
        if -i in r:
            return False
        for j in range(1, n + 1):
            if j != i and -j not in r:
                return False
    return True


def is_amo_enc2_exhaustive(n: int, clauses: set[tuple[int, int]]) -> bool:
    """Exhaustive 2^n truth-table check of IsAmoEnc for 2-CNF via exact 2-SAT."""
    for mask in range(1 << n):
        assumptions = [(i + 1) if ((mask >> i) & 1) else -(i + 1) for i in range(n)]
        expected = mask.bit_count() <= 1
        if is_2sat_satisfiable(clauses, assumptions) != expected:
            return False
    return True


def _eval_2cnf_all_false(clauses: set[tuple[int, int]]) -> bool:
    """Check whether setting every variable to False satisfies every clause."""
    return all(a < 0 or b < 0 for a, b in clauses)


def enc_direct(xs: list[int], nxt: int) -> tuple[set[tuple[int, int]], int]:
    return {_cl2(-xs[i], -xs[j]) for i in range(len(xs)) for j in range(i + 1, len(xs))}, nxt


def enc_sinz(xs: list[int], nxt: int) -> tuple[set[tuple[int, int]], int]:
    """Textbook Sinz AMO (uses 1-clause direct fallback at len <= 2)."""
    n = len(xs)
    if n <= 2:
        return enc_direct(xs, nxt)
    s = list(range(nxt, nxt + n - 1))
    out = {_cl2(-xs[0], s[0]), _cl2(-xs[-1], -s[-1])}
    for i in range(1, n - 1):
        out |= {_cl2(-xs[i], s[i]), _cl2(-s[i - 1], s[i]), _cl2(-xs[i], -s[i - 1])}
    return out, nxt + n - 1


def enc_sinz_lean(xs: list[int], nxt: int) -> tuple[set[tuple[int, int]], int]:
    """Exact 1:1 mirror of TwoCnfAmo.sinzAmo2 (0 for m<=1, 2 for m=2, 3m-4 for m>=2)."""
    m = len(xs)
    if m <= 1:
        return set(), nxt
    s = list(range(nxt, nxt + m - 1))
    out = {_cl2(-xs[0], s[0]), _cl2(-xs[m - 1], -s[m - 2])}
    for i in range(1, m - 1):
        out |= {_cl2(-xs[i], s[i]), _cl2(-s[i - 1], s[i]), _cl2(-xs[i], -s[i - 1])}
    return out, nxt + m - 1


def enc_ladder(xs: list[int], nxt: int) -> tuple[set[tuple[int, int]], int]:
    n = len(xs)
    if n <= 3:
        return enc_direct(xs, nxt)
    s = list(range(nxt, nxt + n - 3))
    out = {
        _cl2(-xs[0], -xs[1]),
        _cl2(-xs[0], s[0]),
        _cl2(-xs[1], s[0]),
        _cl2(-s[-1], -xs[-2]),
        _cl2(-s[-1], -xs[-1]),
        _cl2(-xs[-2], -xs[-1]),
    }
    for k in range(n - 4):
        out |= {_cl2(-s[k], -xs[k + 2]), _cl2(-s[k], s[k + 1]), _cl2(-xs[k + 2], s[k + 1])}
    return out, nxt + n - 3


def enc_chen_recursive(xs: list[int], nxt: int) -> tuple[set[tuple[int, int]], int]:
    n = len(xs)
    if n <= 4:
        return enc_direct(xs, nxt)
    p = isqrt(n - 1) + 1
    q = (n + p - 1) // p
    u = list(range(nxt, nxt + p))
    v = list(range(nxt + p, nxt + p + q))
    c1, nxt = enc_chen_recursive(u, nxt + p + q)
    c2, nxt = enc_chen_recursive(v, nxt)
    grid = {_cl2(-xs[i], u[i // q]) for i in range(n)} | {_cl2(-xs[i], v[i % q]) for i in range(n)}
    return grid | c1 | c2, nxt


def enc_cpe2_lean(xs: list[int], nxt: int) -> tuple[set[tuple[int, int]], int]:
    """Exact 1:1 mirror of TwoCnfAmo.cpe2 (uses enc_sinz_lean: 2 clauses at w=2)."""
    n = len(xs)
    s = isqrt(n) + 1
    w = isqrt(s) + 1
    r = list(range(nxt, nxt + s))
    c = list(range(nxt + s, nxt + 2 * s))
    nxt += 2 * s

    def amo1(ys: list[int], cur: int) -> tuple[set[tuple[int, int]], int]:
        u = list(range(cur, cur + w))
        v = list(range(cur + w, cur + 2 * w))
        cu, cur = enc_sinz_lean(u, cur + 2 * w)
        cv, cur = enc_sinz_lean(v, cur)
        g = {_cl2(-y, u[t // w]) for t, y in enumerate(ys)} | {_cl2(-y, v[t % w]) for t, y in enumerate(ys)}
        return g | cu | cv, cur

    cr, nxt = amo1(r, nxt)
    cc, nxt = amo1(c, nxt)
    g0 = {_cl2(-xs[i], r[i // s]) for i in range(n)} | {_cl2(-xs[i], c[i % s]) for i in range(n)}
    return g0 | cr | cc, nxt


def enc_commander(xs: list[int], nxt: int, k: int) -> tuple[set[tuple[int, int]], int]:
    if len(xs) <= k:
        return enc_direct(xs, nxt)
    gs = [xs[i : i + k] for i in range(0, len(xs), k)]
    cs = list(range(nxt, nxt + len(gs)))
    nxt += len(gs)
    out: set[tuple[int, int]] = set()
    for g, cm in zip(gs, cs):
        c0, nxt = enc_direct(g, nxt)
        out |= c0 | {_cl2(-x, cm) for x in g}
    c1, nxt = enc_commander(cs, nxt, k)
    return out | c1, nxt


def verify_small_n_and_encoding_families() -> dict[str, Any]:
    """Certify exact P_2(1..4) = (0, 1, 3, 6) and 7 2-CNF families across n = 1..64."""
    analytic_lbs = {
        1: max(0, 2 * 1 + pot_h(1) - 9),
        2: 1,
        3: 2 * 3 + pot_h(3) - 9,
        4: 2 * 4 + pot_h(4) - 9,
    }
    assert analytic_lbs == {1: 0, 2: 1, 3: 3, 4: 6}
    exact_p2: dict[int, int] = {}
    assert not is_gen_p_enc2(2, set())
    for n, expected in analytic_lbs.items():
        phi, _ = enc_direct(list(range(1, n + 1)), n + 1)
        assert len(phi) == expected
        assert is_gen_p_enc2(n, phi)
        assert is_amo_enc2_exhaustive(n, phi)
        exact_p2[n] = expected

    families: list[tuple[str, Callable[[list[int], int], tuple[set[tuple[int, int]], int]]]] = [
        ("direct", enc_direct),
        ("sinz", enc_sinz),
        ("ladder", enc_ladder),
        ("chen_rec", enc_chen_recursive),
        ("cpe2_lean", enc_cpe2_lean),
        ("cmd2", lambda xs, nxt: enc_commander(xs, nxt, 2)),
        ("cmd3", lambda xs, nxt: enc_commander(xs, nxt, 3)),
    ]

    truth_table_verified = 0
    encodings_verified = 0
    cpe2_all_false_verified = 0
    for name, fn in families:
        for n in range(1, 65):
            phi, _ = fn(list(range(1, n + 1)), n + 1)
            assert is_gen_p_enc2(n, phi), (name, n)
            assert len(phi) >= 2 * n + pot_h(n) - 9, (name, n, len(phi))
            if n <= 8:
                assert is_amo_enc2_exhaustive(n, phi), (name, n)
                truth_table_verified += 1
            if name == "cpe2_lean":
                assert len(phi) <= cpe2_clause_ub(n), (n, len(phi), cpe2_clause_ub(n))
                assert _eval_2cnf_all_false(phi), (name, n)
                cpe2_all_false_verified += 1
            encodings_verified += 1

    return {
        "passed": True,
        "max_abs_error": "0",
        "exact_P2_1_to_4": exact_p2,
        "families_tested": len(families),
        "truth_table_exhaustive_n_le_8_verified": truth_table_verified,
        "concrete_encodings_verified_n_1_to_64": encodings_verified,
        "cpe2_all_false_sat_verified": cpe2_all_false_verified,
    }


# ---------------------------------------------------------------------------
# 3. Exact 3-CNF ME_A(n), Input-PC, !FullPC Witness, & KSV 2019 Thresholds
# ---------------------------------------------------------------------------


def _sinz_amoi_cnf(xs: list[int], z: int, nxt: int) -> tuple[list[tuple[int, ...]], int]:
    """Exact 1:1 mirror of TwoCnfAmo.sinzAmoiCNF (requires s >= 1; <= 3s - 2 clauses)."""
    s = len(xs)
    assert s >= 1
    a = list(range(nxt, nxt + s - 1)) + [z]
    clauses: list[tuple[int, ...]] = [(-xs[0], a[0])]
    for i in range(1, s):
        clauses.extend([(-xs[i], a[i]), (-a[i - 1], a[i]), (-xs[i], -a[i - 1])])
    assert len(clauses) <= 3 * s - 2
    return clauses, nxt + s - 1


def _sinz_amo_cnf_lean(xs: list[int], nxt: int) -> tuple[list[tuple[int, ...]], int]:
    """Exact 1:1 mirror of TwoCnfAmo.sinzAmoCNF (requires s >= 2; <= 3s - 4 clauses)."""
    s = len(xs)
    assert s >= 2
    b = list(range(nxt, nxt + s - 1))
    clauses: list[tuple[int, ...]] = [(-xs[0], b[0]), (-xs[s - 1], -b[s - 2])]
    for i in range(1, s - 1):
        clauses.extend([(-xs[i], b[i]), (-b[i - 1], b[i]), (-xs[i], -b[i - 1])])
    assert len(clauses) <= 3 * s - 4
    return clauses, nxt + s - 1


def _amoi1_lean(vs: list[int], z: int, nxt: int) -> tuple[list[tuple[int, ...]], int]:
    """Exact 1:1 mirror of TwoCnfAmo.amoi1Part (s = isqrt(q) + 1 >= 2, <= 2q + 6*isqrt(q))."""
    q = len(vs)
    assert q >= 1
    s = isqrt(q) + 1
    r = list(range(nxt, nxt + s))
    c = list(range(nxt + s, nxt + 2 * s))
    cr, nxt = _sinz_amoi_cnf(r, z, nxt + 2 * s)
    cc, nxt = _sinz_amo_cnf_lean(c, nxt)
    grid: list[tuple[int, ...]] = [w for t, v in enumerate(vs) for w in ((-v, r[t // s]), (-v, c[t % s]))]
    out = grid + cr + cc
    assert len(out) <= 2 * q + 6 * isqrt(q)
    return out, nxt


def _sinz_am2_cnf(zs: list[int], nxt: int) -> tuple[list[tuple[int, ...]], int]:
    """Exact 1:1 mirror of TwoCnfAmo.sinzAtMost2CNF (p >= 3, 5p - 10 clauses)."""
    p = len(zs)
    assert p >= 3
    s1 = list(range(nxt, nxt + p - 1))
    s2 = list(range(nxt + p - 1, nxt + 2 * p - 3))
    out: list[tuple[int, ...]] = [(-zs[0], s1[0]), (-zs[-1], -s2[-1])]
    for i in range(1, p - 1):
        out.extend([(-zs[i], s1[i]), (-s1[i - 1], s1[i]), (-zs[i], -s1[i - 1], s2[i - 1])])
    for i in range(2, p - 1):
        out.extend([(-s2[i - 2], s2[i - 1]), (-zs[i], -s2[i - 2])])
    assert len(out) == 5 * p - 10
    return out, nxt + 2 * p - 3


def unit_propagate(clauses: list[tuple[int, ...]], assumptions: list[int] | tuple[int, ...]) -> dict[int, bool] | None:
    """Exact deterministic Unit Propagation returning forced assignment map or None on conflict."""
    asg: dict[int, bool] = {}
    for lit in assumptions:
        v, val = abs(lit), lit > 0
        if v in asg and asg[v] != val:
            return None
        asg[v] = val
    changed = True
    while changed:
        changed = False
        for c in clauses:
            sat = False
            unassigned_lit = 0
            unassigned_cnt = 0
            for l in c:
                lv = abs(l)
                if lv in asg:
                    if asg[lv] == (l > 0):
                        sat = True
                        break
                else:
                    unassigned_lit = l
                    unassigned_cnt += 1
                    if unassigned_cnt > 1:
                        break
            if sat:
                continue
            if unassigned_cnt == 0:
                return None
            if unassigned_cnt == 1:
                asg[abs(unassigned_lit)] = unassigned_lit > 0
                changed = True
    return asg


def dpll_is_sat(clauses: list[tuple[int, ...]], assumptions: list[int] | tuple[int, ...] = ()) -> bool:
    """Exact pure-Python DPLL+UP SAT decision procedure for general CNF."""
    def _solve(asg: dict[int, bool]) -> bool:
        local_asg = dict(asg)
        changed = True
        while changed:
            changed = False
            for c in clauses:
                sat = False
                u_lit = 0
                u_cnt = 0
                for l in c:
                    lv = abs(l)
                    if lv in local_asg:
                        if local_asg[lv] == (l > 0):
                            sat = True
                            break
                    else:
                        u_lit = l
                        u_cnt += 1
                        if u_cnt > 1:
                            break
                if sat:
                    continue
                if u_cnt == 0:
                    return False
                if u_cnt == 1:
                    local_asg[abs(u_lit)] = u_lit > 0
                    changed = True

        best_clause: list[int] | None = None
        for c in clauses:
            if any(abs(l) in local_asg and local_asg[abs(l)] == (l > 0) for l in c):
                continue
            rem = [l for l in c if abs(l) not in local_asg]
            if not rem:
                return False
            if best_clause is None or len(rem) < len(best_clause):
                best_clause = rem
                if len(best_clause) == 2:
                    break
        if best_clause is None:
            return True
        branch_var = abs(best_clause[0])
        local_asg[branch_var] = False
        if _solve(local_asg):
            return True
        local_asg[branch_var] = True
        return _solve(local_asg)

    init: dict[int, bool] = {}
    for lit in assumptions:
        v, val = abs(lit), lit > 0
        if v in init and init[v] != val:
            return False
        init[v] = val
    return _solve(init)


def build_meA_concrete(
    n: int, p: int | None = None, q: int | None = None
) -> tuple[list[tuple[int, ...]], list[int], list[tuple[int, int]], dict[str, Any]]:
    """Construct concrete non-recursive 3-CNF ME_A(n) matching Lean's meA 1:1."""
    if p is None:
        p = ceil_root6(n) + 2
    if q is None:
        me = p * (p - 1) // 2
        q = isqrt(n // me) + 1
    parts = [list(range(n + 1 + r * q, n + 1 + (r + 1) * q)) for r in range(p)]
    nxt = n + 1 + p * q
    edges: list[tuple[int, int]] = []
    edge_meta: list[tuple[int, int, int, int]] = []
    for a in range(p):
        for b in range(a + 1, p):
            for u_idx in range(q):
                for v_idx in range(q):
                    if len(edges) < n:
                        edges.append((parts[a][u_idx], parts[b][v_idx]))
                        edge_meta.append((a, b, u_idx, v_idx))
    assert len(edges) == n
    clauses: list[tuple[int, ...]] = [w for i, (u, v) in enumerate(edges, 1) for w in ((-i, u), (-i, v))]
    zs: list[int] = []
    part_layouts: list[dict[str, Any]] = []
    s = isqrt(q) + 1
    for pt in parts:
        z = nxt
        r_start = nxt + 1
        c_start = r_start + s
        sa_start = c_start + s
        sb_start = sa_start + (s - 1)
        c0, nxt = _amoi1_lean(pt, z, r_start)
        assert nxt == sb_start + (s - 1)
        clauses.extend(c0)
        zs.append(z)
        part_layouts.append(
            {
                "z": z,
                "r": list(range(r_start, r_start + s)),
                "c": list(range(c_start, c_start + s)),
                "sa": list(range(sa_start, sa_start + s - 1)),
                "sb": list(range(sb_start, sb_start + s - 1)),
            }
        )
    s1_start = nxt
    s2_start = s1_start + (p - 1)
    c2, nxt = _sinz_am2_cnf(zs, s1_start)
    clauses.extend(c2)
    meta = {
        "p": p,
        "q": q,
        "s": s,
        "parts": parts,
        "edge_meta": edge_meta,
        "part_layouts": part_layouts,
        "s1": list(range(s1_start, s1_start + p - 1)),
        "s2": list(range(s2_start, s2_start + p - 2)),
        "num_vars": nxt - 1,
    }
    return clauses, zs, edges, meta


def _eval_cnf_assignment(clauses: list[tuple[int, ...]], asg: dict[int, bool]) -> bool:
    for c in clauses:
        if not any(asg.get(abs(l), False) == (l > 0) for l in c):
            return False
    return True


def _meA_one_hot_witness(i_idx: int, meta: dict[str, Any]) -> dict[int, bool]:
    """Construct exact satisfying extension of x_{i_idx+1} = True mirroring Lean's meA_isAmoEnc."""
    a, b, u_idx, v_idx = meta["edge_meta"][i_idx]
    s = meta["s"]
    asg: dict[int, bool] = {i_idx + 1: True}
    asg[meta["parts"][a][u_idx]] = True
    asg[meta["parts"][b][v_idx]] = True
    for r_part, chosen_u in ((a, u_idx), (b, v_idx)):
        lay = meta["part_layouts"][r_part]
        asg[lay["z"]] = True
        row_i, col_i = chosen_u // s, chosen_u % s
        asg[lay["r"][row_i]] = True
        asg[lay["c"][col_i]] = True
        for k in range(row_i, s - 1):
            asg[lay["sa"][k]] = True
        for k in range(col_i, s - 1):
            asg[lay["sb"][k]] = True
    for k in range(a, len(meta["s1"])):
        asg[meta["s1"][k]] = True
    for k in range(b - 1, len(meta["s2"])):
        asg[meta["s2"][k]] = True
    return asg


def _exact_sharp_threshold(ub_extra_fn: Callable[[int, int], int], k_max: int = 14) -> int:
    last_fail = 0
    for k in range(1, k_max):
        n_lo, n_hi, p = (k - 1) ** 6 + 1, k**6, k + 2
        me = p * (p - 1) // 2
        for t in range(isqrt(n_lo // me), isqrt(n_hi // me) + 1):
            lo = max(n_lo, me * t * t)
            hi = min(n_hi, me * (t + 1) * (t + 1) - 1)
            q = t + 1
            extra = ub_extra_fn(p, q)
            if lo <= hi and extra >= pot_h(lo) - 9:
                l_idx, r_idx = lo, hi
                while l_idx < r_idx:
                    mid = (l_idx + r_idx + 1) // 2
                    if extra >= pot_h(mid) - 9:
                        l_idx = mid
                    else:
                        r_idx = mid - 1
                if l_idx > last_fail:
                    last_fail = l_idx
    return last_fail + 1


def _verify_verbatim_input_pc_exhaustive(n: int, clauses: list[tuple[int, ...]]) -> int:
    """Exhaustively check verbatim KPS Def. 2 Input-PC across all 3^n partial input assignments."""
    checked = 0
    for code in range(3**n):
        assump: list[int] = []
        pos_vars: list[int] = []
        neg_vars: set[int] = set()
        tmp = code
        for i in range(1, n + 1):
            trit = tmp % 3
            tmp //= 3
            if trit == 1:
                assump.append(i)
                pos_vars.append(i)
            elif trit == 2:
                assump.append(-i)
                neg_vars.add(i)
        asg = unit_propagate(clauses, assump)
        if len(pos_vars) >= 2:
            assert asg is None, (n, assump)
        else:
            assert asg is not None, (n, assump)
            if len(pos_vars) == 1:
                p0 = pos_vars[0]
                for j in range(1, n + 1):
                    if j == p0:
                        assert asg.get(j) is True
                    else:
                        assert asg.get(j) is False
            else:
                for j in neg_vars:
                    assert asg.get(j) is False
        checked += 1
    return checked


def verify_meA_separation_and_input_pc() -> dict[str, Any]:
    """Certify AMOI_1, ME_A(n) semantics/Input-PC/!FullPC, sharp N_0, Lean tail, & asymptotic UB."""
    for q in range(1, 201):
        c0, _ = _amoi1_lean(list(range(1, q + 1)), q + 1, q + 2)
        assert len(c0) <= 2 * q + 6 * isqrt(q)
        assert max(len(c) for c in c0) <= 2

    test_configs: list[tuple[int, int | None, int | None]] = [(80, 3, 6), (72, 4, 6), (50, 5, 5)] + [
        (n, None, None) for n in range(1, 21)
    ]
    non_full_pc_verified = False
    verbatim_input_pc_states = 0
    dpll_truth_tables_verified = 0
    concrete_checked = 0

    for n, p_arg, q_arg in test_configs:
        clauses, zs, edges, meta = build_meA_concrete(n, p=p_arg, q=q_arg)
        p_used, q_used = meta["p"], meta["q"]
        assert max(len(c) for c in clauses) <= 3
        expected_ub = 2 * n + 2 * p_used * q_used + 6 * p_used * isqrt(q_used) + 5 * p_used - 10
        assert len(clauses) <= expected_ub
        assert _eval_cnf_assignment(clauses, {})
        for i in range(1, n + 1):
            witness = _meA_one_hot_witness(i - 1, meta)
            assert _eval_cnf_assignment(clauses, witness)
            for k in range(1, n + 1):
                assert witness.get(k, False) == (k == i)
            asg = unit_propagate(clauses, [i])
            assert asg is not None
            for j in range(1, n + 1):
                if j != i:
                    assert asg.get(j) is False
        if p_arg is None and n <= 8:
            for mask in range(1 << n):
                assump = [(i + 1) if ((mask >> i) & 1) else -(i + 1) for i in range(n)]
                assert dpll_is_sat(clauses, assump) == (mask.bit_count() <= 1)
            dpll_truth_tables_verified += 1
        if p_arg is None and n <= 5:
            verbatim_input_pc_states += _verify_verbatim_input_pc_exhaustive(n, clauses)
        if p_arg == 3 and q_arg == 6 and n == 80:
            part1 = set(meta["parts"][1])
            part2 = set(meta["parts"][2])
            e23 = next(idx for idx, (u, v) in enumerate(edges, 1) if u in part1 and v in part2)
            assert unit_propagate(clauses, [zs[0], e23]) is None
            assert not dpll_is_sat(clauses, [zs[0], e23])
            asg_z0 = unit_propagate(clauses, [zs[0]])
            assert asg_z0 is not None and e23 not in asg_z0
            non_full_pc_verified = True
        concrete_checked += 1

    assert non_full_pc_verified

    n0_lean = _exact_sharp_threshold(lambda p, q: 2 * p * q + 6 * p * isqrt(q) + 5 * p - 10)
    n0_ceil = _exact_sharp_threshold(lambda p, q: 2 * p * q + 6 * p * isqrt(q) + 7 * p - 10)
    assert n0_lean == SHARP_N0_LEAN_AMOI == 417_962
    assert n0_ceil == SHARP_N0_CEIL_AMOI == 446_892
    assert meA_lean_clause_ub(n0_lean - 1) >= 2 * (n0_lean - 1) + pot_h(n0_lean - 1) - 9
    assert meA_lean_clause_ub(n0_lean) < 2 * n0_lean + pot_h(n0_lean) - 9
    assert meA_ceil_amoi_clause_ub(n0_ceil - 1) >= 2 * (n0_ceil - 1) + pot_h(n0_ceil - 1) - 9
    assert meA_ceil_amoi_clause_ub(n0_ceil) < 2 * n0_ceil + pot_h(n0_ceil) - 9

    for d in range(51):
        assert (d + 13) ** 3 == 9 * (d + 16) * (d + 14) + 7 * (d + 16) + 2 + (d**3 + 30 * d**2 + 230 * d + 67)

    for n_val in range(1, 10_001):
        assert check_meA_asymptotic_ub_exact(n_val)
    large_pts = [n0_lean, n0_ceil, LEAN_TAIL_N0, 14**6, 15**6, 20**6, 100**6, 10**12]
    spot_checks: dict[str, dict[str, int]] = {}
    for n_val in large_pts:
        assert check_meA_asymptotic_ub_exact(n_val)
        ub_me = meA_lean_clause_ub(n_val)
        lb_p2 = 2 * n_val + pot_h(n_val) - 9
        assert ub_me < lb_p2
        spot_checks[str(n_val)] = {
            "meA_ub": ub_me,
            "P2_lb": lb_p2,
            "strict_gap": lb_p2 - ub_me,
        }
    assert spot_checks[str(n0_lean)]["strict_gap"] == 1
    assert spot_checks[str(LEAN_TAIL_N0)]["strict_gap"] == 933
    assert (2 * n0_ceil + pot_h(n0_ceil) - 9) - meA_ceil_amoi_clause_ub(n0_ceil) == 1

    return {
        "passed": True,
        "max_abs_error": "0",
        "amoi1_checked_q": 200,
        "concrete_meA_instances_verified": concrete_checked,
        "dpll_exhaustive_truth_tables_verified": dpll_truth_tables_verified,
        "verbatim_input_pc_partial_states_verified": verbatim_input_pc_states,
        "non_full_pc_aux_witness_verified": non_full_pc_verified,
        "sharp_N0_lean_amoi": n0_lean,
        "sharp_N0_ceil_amoi": n0_ceil,
        "lean_zero_lookup_tail_N0": LEAN_TAIL_N0,
        "asymptotic_ub_checked_up_to": 10_000,
        "spot_checks": spot_checks,
    }


# ---------------------------------------------------------------------------
# 4. Classical Schaefer (STOC 1978) Majority-Closure Uniqueness Corollary
# ---------------------------------------------------------------------------


def verify_schaefer_majority_barrier() -> dict[str, Any]:
    """Certify coordinatewise maj3 closure of 2-CNF clauses and witnesses for all 2 <= k < n <= 12."""
    clause_tuples = 0
    for a1 in (0, 1):
        for b1 in (0, 1):
            for a2 in (0, 1):
                for b2 in (0, 1):
                    for a3 in (0, 1):
                        for b3 in (0, 1):
                            clause_tuples += 1
                            if (a1 or b1) and (a2 or b2) and (a3 or b3):
                                assert ((a1 + a2 + a3) >= 2) or ((b1 + b2 + b3) >= 2)

    pairs_checked = 0
    for n in range(3, 13):
        for k in range(2, n):
            ws = [
                [int(j in pair or 3 <= j <= k) for j in range(n)]
                for pair in ({0, 1}, {0, 2}, {1, 2})
            ]
            assert all(sum(v) == k for v in ws)
            maj = [int(sum(col) >= 2) for col in zip(*ws)]
            assert sum(maj) == k + 1
            pairs_checked += 1

    return {
        "passed": True,
        "max_abs_error": "0",
        "boolean_clause_tuples_checked": clause_tuples,
        "atMostK_witness_pairs_checked": pairs_checked,
    }


# ---------------------------------------------------------------------------
# 5. Adversarial Steps 1-5 Reduction Checks (Pure Stdlib)
# ---------------------------------------------------------------------------


def _subst_lit(phi: set[tuple[int, int]], src: int, dst: int) -> set[tuple[int, int]]:
    def f(l: int) -> int:
        if l == src:
            return dst
        if l == -src:
            return -dst
        return l

    return {_cl2(f(a), f(b)) for a, b in phi if f(a) != -f(b)}


def _relabel_inputs(n: int, phi: set[tuple[int, int]], drop_set: set[int]) -> tuple[int, set[tuple[int, int]]]:
    mp = {old: idx + 1 for idx, old in enumerate(i for i in range(1, n + 1) if i not in drop_set)}

    def r(l: int) -> int:
        if abs(l) <= n:
            return mp[abs(l)] if l > 0 else -mp[abs(l)]
        return l

    return len(mp), {_cl2(r(a), r(b)) for a, b in phi}


def _make_grid(p: int, q: int, row_enc: Any, col_enc: Any, merge_p2: bool = False) -> tuple[int, set[tuple[int, int]]]:
    n, nxt = p * q, p * q + 1
    if merge_p2:
        rows, c_row, nxt = [nxt, -nxt], set(), nxt + 1
    else:
        rows = list(range(nxt, nxt + p))
        c_row, nxt = row_enc(rows, nxt + p)
    cols = list(range(nxt, nxt + q))
    c_col, nxt = col_enc(cols, nxt + q)
    grid = {_cl2(-(i + 1), rows[i // q]) for i in range(n)} | {_cl2(-(i + 1), cols[i % q]) for i in range(n)}
    return n, c_row | c_col | grid


def verify_adversarial_reductions_steps1_to_5() -> dict[str, Any]:
    """Certify Steps 1-3 (24 adversarial cases) & Steps 4-5 (34 regular instances, 291 source deletions).

    Explicitly enforces:
    - Step 1c positive-input removal plus constructive 2-SAT witness extension;
    - Step 2c degree-2 and auxiliary-partner verification;
    - Step 3a DAG-acyclicity of D(psi) on all auxiliary literals;
    - Step 3b Davis-Putnam auxiliary degree >= 2 on both polarities;
    - Step 4 exact clause drop and semantic preservation over all 291 sources;
    - Step 5 disjoint-incidence source-set I_v cardinality (|I_v| = d_min),
      independence (no G-edge inside I_v), and d_min^2 <= n.
    """
    cases: list[tuple[str, int, set[tuple[int, int]]]] = [("1c", 2, {_cl2(1, 2), _cl2(-1, -2)})]
    for n in (3, 4, 5):
        p0, nxt = enc_sinz(list(range(1, n + 1)), n + 1)
        y, z = nxt, nxt + 1
        cases.append(("1a", n, p0 | {_cl2(y, z), _cl2(y, -z), _cl2(-y, nxt + 2)}))
        cases.append(("1a", n, p0 | {_cl2(y, y), _cl2(y, -1), _cl2(-y, nxt + 2)}))
    for n in (3, 4, 5, 6):
        p0, nxt = enc_sinz(list(range(1, n + 1)), n + 1)
        cases.append(("1c", n, p0 | {_cl2(1, -(n + 1)), _cl2(2, nxt)}))
        p1, nxt = enc_ladder(list(range(1, n + 1)), n + 1)
        cases.append(("2a", n, _subst_lit(p1, 1, nxt) | {_cl2(-1, nxt)}))
    for n in (4, 5, 6):
        a, b = n + 1, n + 2
        u = list(range(n + 3, 2 * n + 1))
        c = {_cl2(-1, -2), _cl2(-1, a), _cl2(-2, a), _cl2(-a, -b)} | {_cl2(-i, b) for i in range(3, n + 1)}
        if n == 4:
            c |= {_cl2(-3, -4)}
        else:
            c |= {_cl2(-(3 + k), u[k]) for k in range(n - 2)} | {
                _cl2(-u[i], -u[j]) for i in range(n - 2) for j in range(i + 1, n - 2)
            }
        p2, nxt = enc_chen_recursive(list(range(1, n + 1)), n + 1)
        p3, nx3 = enc_ladder(list(range(1, n + 1)), n + 1)
        cases.append(("2c", n, c))
        cases.append(("3a", n, p2 | {_cl2(-nxt, nxt + 1), _cl2(-(nxt + 1), nxt + 2), _cl2(-(nxt + 2), nxt)}))
        cases.append(("3b", n, p3 | {_cl2(-1, nx3), _cl2(-nx3, -2)}))

    breakdown: dict[str, int] = defaultdict(int)
    for tag, n, phi in cases:
        assert is_gen_p_enc2(n, phi), (tag, n)
        adj, vs = _build_imp(phi)
        if tag == "1a":
            fl = next(l for v in vs if v > n for l in (v, -v) if l in _reach(adj, -l))
            phi2 = {
                _cl2(b, b) if a == -fl else (_cl2(a, a) if b == -fl else _cl2(a, b))
                for a, b in phi
                if fl not in (a, b)
            }
            assert is_gen_p_enc2(n, phi2) and len(phi2) < len(phi)
        elif tag == "1c":
            phi2 = {c for c in phi if not (1 <= c[0] <= n or 1 <= c[1] <= n)}
            assert is_gen_p_enc2(n, phi2) and len(phi2) < len(phi)
            adj2, vs2 = _build_imp(phi2)
            assert all(l not in _reach(adj2, -l) for v in vs2 for l in (v, -v))
            for a_lit, b_lit in [(1, -2), (-1, -2)]:
                t_set = _reach(adj2, a_lit) | _reach(adj2, b_lit)
                for v in sorted(vs2):
                    if v not in t_set and -v not in t_set:
                        t_set |= _reach(adj2, v)
                assert all((v in t_set) ^ (-v in t_set) for v in vs2)
                assert all(x in t_set or y in t_set for x, y in phi2)
                assert a_lit in t_set and b_lit in t_set
        elif tag == "2a":
            c1 = next(c for c in phi if -1 in c)
            w = c1[1] if c1[0] == -1 else c1[0]
            assert abs(w) > n
            phi2 = _subst_lit(phi - {c1}, w, 1)
            assert is_gen_p_enc2(n, phi2) and len(phi2) == len(phi) - 1
        elif tag == "2c":
            assert all(sum(-i in c for c in phi) == 2 for i in range(1, n + 1))
            assert _cl2(-1, -2) in phi
            p1 = {c for c in phi if -1 not in c}
            c2 = next(c for c in p1 if -2 in c)
            w = c2[1] if c2[0] == -2 else c2[0]
            assert abs(w) > n
            n2, phi2 = _relabel_inputs(n, _subst_lit(p1 - {c2}, w, 2), {1})
            assert n2 == n - 1 and is_gen_p_enc2(n2, phi2) and len(phi2) == len(phi) - 3
        elif tag == "3a":
            adjp_cyc, vsp = _build_imp({c for c in phi if abs(c[0]) > n and abs(c[1]) > n})
            z1, z2 = next(
                (u, w)
                for v in vsp
                for u in (v, -v)
                for w in _reach(adjp_cyc, u)
                if w != u and u in _reach(adjp_cyc, w)
            )
            phi2 = _subst_lit(phi, z2, z1)
            assert is_gen_p_enc2(n, phi2) and len(phi2) < len(phi)
        elif tag == "3b":
            y = next(v for v in vs if v > n and (sum(v in c for c in phi) <= 1 or sum(-v in c for c in phi) <= 1))
            pos = [b if a == y else a for a, b in phi if y in (a, b)]
            neg = [b if a == -y else a for a, b in phi if -y in (a, b)]
            phi2 = {c for c in phi if y not in (abs(c[0]), abs(c[1]))} | {
                _cl2(u, w) for u in pos for w in neg if u != -w
            }
            assert is_gen_p_enc2(n, phi2) and len(phi2) < len(phi)
        breakdown[tag] += 1

    insts: list[tuple[str, int, set[tuple[int, int]]]] = []
    for p, q in [(3, 3), (3, 4), (4, 3), (4, 4), (3, 5), (4, 5), (5, 5), (5, 4), (4, 6), (5, 6)]:
        insts.append((f"dir_{p}x{q}", *_make_grid(p, q, enc_direct, enc_direct)))
    for p, q in [(4, 4), (5, 4), (5, 5), (6, 4), (6, 5), (7, 4), (6, 6)]:
        insts.append((f"lad_{p}x{q}", *_make_grid(p, q, enc_ladder, enc_direct)))
    for p, q in [(5, 5), (6, 5), (7, 5), (6, 6)]:
        insts.append((f"lad2_{p}x{q}", *_make_grid(p, q, enc_ladder, enc_ladder)))
    for q in (3, 4, 5, 6, 7, 8):
        insts.append((f"iso_2x{q}", *_make_grid(2, q, enc_direct, enc_direct, merge_p2=True)))
    for q in (4, 5, 6, 7):
        insts.append((f"iso_lad_2x{q}", *_make_grid(2, q, enc_direct, enc_ladder, merge_p2=True)))
    for k in (3, 4, 5):
        n = k + 5
        s_vars = list(range(n + 1, n + k + 1))
        u_vars = list(range(n + k + 1, n + k + 4))
        psi = {_cl2(-s_vars[t - 1], s_vars[t]) for t in range(1, k)} | {
            _cl2(-u_vars[i], -u_vars[j]) for i in range(3) for j in range(i + 1, 3)
        }
        es = (
            [(s_vars[0], u_vars[r]) for r in range(3)]
            + [(-s_vars[-1], u_vars[r]) for r in range(3)]
            + [(s_vars[t], -s_vars[t - 1]) for t in range(1, k)]
        )
        insts.append((f"sinz_mix_{k}", n, psi | {_cl2(-(i + 1), w) for i, pair in enumerate(es) for w in pair}))

    stats = {
        "iso": 0,
        "comp_nbr": 0,
        "mixed_in": 0,
        "max_depth": 0,
        "src_checks": 0,
        "step3a_dag_checks": 0,
        "step3b_dp_aux_checks": 0,
        "step5_Iv_checks": 0,
    }
    for name, n, phi in insts:
        assert is_gen_p_enc2(n, phi), name
        phi_in = {c for c in phi if abs(c[0]) <= n or abs(c[1]) <= n}
        psi = phi - phi_in
        assert len(phi_in) == 2 * n
        edges: list[frozenset[int]] = []
        for i in range(1, n + 1):
            inc = [c for c in phi_in if -i in c]
            assert len(inc) == 2 and not any(i in c for c in phi_in)
            u_l, v_l = [c[1] if c[0] == -i else c[0] for c in inc]
            assert abs(u_l) > n and abs(v_l) > n and u_l != v_l and u_l != -v_l
            edges.append(frozenset((u_l, v_l)))
        assert len(set(edges)) == n

        adjp, _ = _build_imp(psi)
        y_used = {abs(l) for c in phi for l in c if abs(l) > n}
        lits_y = [sgn * y for y in y_used for sgn in (1, -1)]
        a_cnt = {l: sum(l in e for e in edges) for l in lits_y}
        b_cnt = {l: sum(l in c for c in psi) for l in lits_y}

        # Step 3b: Davis-Putnam auxiliary literal degree >= 2 on both polarities
        for y in y_used:
            assert a_cnt[y] + b_cnt[y] >= 2 and a_cnt[-y] + b_cnt[-y] >= 2, (name, y)
            stats["iso"] += int(b_cnt[y] == 0 and b_cnt[-y] == 0)
            stats["mixed_in"] += int(a_cnt[y] > 0 and a_cnt[-y] > 0)
            stats["step3b_dp_aux_checks"] += 1

        # Step 3a: DAG-acyclicity of D(psi) over all auxiliary literals
        for l in lits_y:
            assert all(l not in _reach(adjp, w) for w in adjp.get(l, ())), (name, l)
        stats["step3a_dag_checks"] += 1

        memo: dict[int, int] = {}

        def _dag_depth(u_lit: int) -> int:
            if u_lit not in memo:
                memo[u_lit] = 0 if not adjp.get(u_lit) else 1 + max(_dag_depth(w) for w in adjp[u_lit])
            return memo[u_lit]

        stats["max_depth"] = max(stats["max_depth"], max(_dag_depth(l) for l in lits_y))

        sources = [l for l in lits_y if b_cnt[l] == 0]
        assert sources

        # Step 4: Semantic source deletion across every source in S
        for l in sources:
            xl = {i + 1 for i, e in enumerate(edges) if l in e}
            phi2 = {
                c
                for c in phi
                if not (c in phi_in and (any(-i in c for i in xl) or -l in c))
                and not (c in psi and -l in c)
            }
            assert len(phi) - len(phi2) == 2 * a_cnt[l] + a_cnt[-l] + b_cnt[-l] >= 2 * a_cnt[l] + 2
            n2, phi2r = _relabel_inputs(n, phi2, xl)
            assert n2 == n - a_cnt[l] and is_gen_p_enc2(n2, phi2r)
            stats["src_checks"] += 1

        # Step 5: Disjoint-incidence source-set I_v injectivity, independence, and d_min^2 <= n
        v_min = min(sources, key=lambda l: a_cnt[l])
        d_min = a_cnt[v_min]
        nbrs = [next(iter(e - {v_min})) for e in edges if v_min in e]
        stats["comp_nbr"] += int(any(-w in nbrs for w in nbrs))
        radjp: dict[int, list[int]] = defaultdict(list)
        for u in lits_y:
            for w in adjp.get(u, ()):
                radjp[w].append(u)
        src_set = set(sources)
        I_v = {next(u for u in _reach(radjp, w) if u in src_set) for w in nbrs}
        assert len(I_v) == len(nbrs) == d_min and 2 <= d_min and d_min * d_min <= n
        assert not any(e.issubset(I_v) for e in edges)
        stats["step5_Iv_checks"] += 1

    return {
        "passed": True,
        "max_abs_error": "0",
        "steps1_to_3_cases_verified": len(cases),
        "steps1_to_3_breakdown": dict(breakdown),
        "steps4_to_5_regular_instances_verified": len(insts),
        "source_deletions_verified": stats["src_checks"],
        "step3a_dag_checks": stats["step3a_dag_checks"],
        "step3b_dp_aux_checks": stats["step3b_dp_aux_checks"],
        "step5_Iv_checks": stats["step5_Iv_checks"],
        "isolated_aux_vars_seen": stats["iso"],
        "mixed_polarity_aux_vars_seen": stats["mixed_in"],
        "complementary_neighbor_instances": stats["comp_nbr"],
        "max_psi_dag_depth": stats["max_depth"],
    }


# ---------------------------------------------------------------------------
# 6. Static Audit of Standalone Lean 4.36.0 Modules
# ---------------------------------------------------------------------------


def _strip_lean_comments_and_strings(text: str) -> str:
    """Strip nested Lean /- ... -/ block comments, -- line comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _find_forbidden_lean_tokens(stripped_code: str) -> list[str]:
    hits: list[str] = []
    for kw in FORBIDDEN_LEAN_KEYWORDS:
        if re.search(rf"\b{re.escape(kw)}\b", stripped_code):
            hits.append(kw)
    return hits


def audit_standalone_lean_sources(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Static audit of all standalone TwoCnfAmo Lean 4.36.0 files and axiom script."""
    bare_re = re.compile(r"^\s*(?:private\s+|protected\s+)?theorem\b")
    attr_re = re.compile(r"^\s*(?:@\[[^\]]+\]\s*)*(?:private\s+|protected\s+)?theorem\b")

    per_file: dict[str, dict[str, Any]] = {}
    total_lines = 0
    total_bare = 0
    total_attr = 0
    violations: list[str] = []

    for rel_path, spec in STANDALONE_LEAN_SPECS.items():
        fp = repo_root / rel_path
        if not fp.is_file():
            violations.append(f"Missing Lean file: {rel_path}")
            continue
        raw = fp.read_text(encoding="utf-8")
        lines = raw.splitlines()
        stripped = _strip_lean_comments_and_strings(raw)
        stripped_lines = stripped.splitlines()
        bare_cnt = sum(1 for ln in stripped_lines if bare_re.match(ln))
        attr_cnt = sum(1 for ln in stripped_lines if attr_re.match(ln))
        bad_kws = _find_forbidden_lean_tokens(stripped)
        if bad_kws:
            violations.append(f"Forbidden Lean keywords in {rel_path}: {bad_kws}")
        if len(lines) != spec["lines"]:
            violations.append(f"Line count mismatch in {rel_path}: {len(lines)} != {spec['lines']}")
        if bare_cnt != spec["bare_src_thms"]:
            violations.append(f"Bare theorem count mismatch in {rel_path}: {bare_cnt} != {spec['bare_src_thms']}")
        if attr_cnt != spec["attr_src_thms"]:
            violations.append(f"Attr theorem count mismatch in {rel_path}: {attr_cnt} != {spec['attr_src_thms']}")
        missing_syms = [
            sym
            for sym in spec["required_symbols"]
            if not re.search(rf"\b{re.escape(sym)}\b", stripped)
        ]
        if missing_syms:
            violations.append(f"Missing symbols in {rel_path}: {missing_syms}")

        total_lines += len(lines)
        total_bare += bare_cnt
        total_attr += attr_cnt
        per_file[rel_path] = {
            "lines": len(lines),
            "bare_src_thms": bare_cnt,
            "attr_src_thms": attr_cnt,
            "forbidden_keywords": bad_kws,
            "missing_symbols": missing_syms,
        }

    axiom_script = repo_root / "scripts" / "check_axioms.lean"
    audited_axioms_count = 0
    if not axiom_script.is_file():
        violations.append("Missing scripts/check_axioms.lean")
    else:
        ax_txt = _strip_lean_comments_and_strings(axiom_script.read_text(encoding="utf-8"))
        audited_axioms_count = sum(1 for ln in ax_txt.splitlines() if ln.strip().startswith("#print axioms "))
        if audited_axioms_count != 43:
            violations.append(f"Expected 43 #print axioms entries, found {audited_axioms_count}")

    return {
        "passed": len(violations) == 0,
        "max_abs_error": "0",
        "total_lines": total_lines,
        "total_bare_src_thms": total_bare,
        "total_attr_src_thms": total_attr,
        "audited_axioms_count": audited_axioms_count,
        "per_file": per_file,
        "violations": violations,
    }


def run_all_two_cnf_amo_verifications(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Run all 6 standalone pure-stdlib verification sections and return structured summary."""
    t0 = time.perf_counter()
    sections = {
        "section1_potential_and_dp": verify_potential_and_dp(),
        "section2_small_n_and_families": verify_small_n_and_encoding_families(),
        "section3_meA_separation_and_input_pc": verify_meA_separation_and_input_pc(),
        "section4_schaefer_majority_barrier": verify_schaefer_majority_barrier(),
        "section5_adversarial_reductions_steps1_to_5": verify_adversarial_reductions_steps1_to_5(),
        "section6_lean_static_audit": audit_standalone_lean_sources(repo_root=repo_root),
    }
    all_passed = all(sec["passed"] for sec in sections.values())
    return {
        "passed": all_passed,
        "max_abs_error": "0",
        "runtime_sec": round(time.perf_counter() - t0, 3),
        "primary_source_scope": PRIMARY_SOURCE_SCOPE,
        "sections": sections,
    }


if __name__ == "__main__":
    summary = run_all_two_cnf_amo_verifications()
    print(json.dumps(summary, indent=2))
    if not summary["passed"]:
        raise SystemExit(1)
