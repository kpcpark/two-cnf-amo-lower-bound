# Tight `2n + 4√n - O(1)` Lower Bound for 2-CNF `AtMostOne` Encodings & 3-CNF Separation

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![VeriCrate](https://vericrate.pages.dev/badge/two-cnf-amo-lower-bound.svg)](https://vericrate.pages.dev/registry/two-cnf-amo-lower-bound)

Formally verified in **Lean 4.36.0 + Mathlib4** (`3,683` total lines across `4` modular proof files plus barrel entry, `132` `theorem` declarations [`124` bare + `8` `@[simp]`], `0` `sorry` placeholders, `0` proof linter warnings, `43` audited principal theorems depending strictly on `[propext, Classical.choice, Quot.sound]`), accompanied by a **100% pure-stdlib Python** exact verification suite (`verify/run_verify.py` with zero external packages, `20/20` `pytest` passing, `max_abs_error = 0`) and a self-contained full-proof manuscript (`paper/Main.tex`).

> **A Tight `2n + 4√n - O(1)` Clause Lower Bound for 2-CNF `AtMostOne` Encodings and Unconditional 3-CNF Propagation-Complete Separation**
> Yoon-Jong Lee (2026) · ORCID: [`0009-0003-8085-8815`](https://orcid.org/0009-0003-8085-8815)
> Resolving the Section 6 conjecture of Andrew Krapivin, Benjamin Przybocki, and Bernardo Subercaseaux, *Near-Optimal Encodings of Cardinality Constraints* (SAT 2026, LIPIcs Vol. 377, pp. 23:1–23:17, DOI [`10.4230/LIPIcs.SAT.2026.23`](https://doi.org/10.4230/LIPIcs.SAT.2026.23); full version [`arXiv:2603.28954v2`](https://arxiv.org/abs/2603.28954)), and unconditionally resolving Question 7.1 of Petr Kučera, Petr Savický, and Vojtěch Vorel, *A lower bound on CNF encodings of the at-most-one constraint* (*Theor. Comput. Sci.* **762**, 2019, pp. 51–73, DOI [`10.1016/j.tcs.2018.09.003`](https://doi.org/10.1016/j.tcs.2018.09.003), [`arXiv:1704.08934v3`](https://arxiv.org/abs/1704.08934)) in the negative.

- **Repository:** [`kpcpark/two-cnf-amo-lower-bound`](https://github.com/kpcpark/two-cnf-amo-lower-bound)
- **Concept DOI (all versions):** [`10.5281/zenodo.24735244`](https://doi.org/10.5281/zenodo.24735244)
- **Latest Version DOI (`v1.1.0`, December 27, 2026):** [`10.5281/zenodo.25669215`](https://doi.org/10.5281/zenodo.25669215) *(manuscript and citation revision incorporating feedback from Petr Savický; strict 0-diff on all `.lean` and `verify/` files relative to `v1.0.0`)*
- **Initial Version DOI (`v1.0.0`, December 2, 2026):** [`10.5281/zenodo.24735245`](https://doi.org/10.5281/zenodo.24735245)

---

## 1. Main Theorems Formalized

1. **Main Theorem 1 — Universal `2n + 4√n - O(1)` 2-CNF Lower Bound (`P2_potH_lower_bound`, `P2_real_lower_bound`, `two_cnf_amo_lower_bound`; intermediate integer step `P2_sq_lower_bound`):**
   - For every integer $n \ge 1$ and every width $\le 2$ generalized P-encoding (in particular, every width $\le 2$ CNF encoding $\varphi$ of $\mathsf{AtMostOne}(x_1,\dots,x_n)$, with no propagation-completeness, monotonicity, or auxiliary-minimality assumptions):
     $`2n + \mathrm{potH}(n) \le P_2(n) + 9 \le \lvert \varphi \rvert + 9`$ and $`P_2(n) > 2n + 4\sqrt{n} - 12`$.
   - Resolves Krapivin–Przybocki–Subercaseaux (SAT 2026, Section 6) with $O(1)$ additive error (strengthening $-o(\sqrt{n})$ to $-12$) and doubles Kučera–Savický–Vorel's static Mantel/spanning-tree coefficient from $2\sqrt{n}$ to $4\sqrt{n}$ via an inductive 2-CNF DAG-source deletion + Davis–Putnam auxiliary degree $\ge 2$ + disjoint-incidence source-degree ($`d_{\min}^2 \le n`$) recurrence and exact piecewise integer potential `potH`.

2. **Main Theorem 3 — Non-Recursive 2-Level Chen Product Upper Bound & Exact Limit $= 4$ (`cpe2_card_le`, `P2_chen_upper_bound`, `P2_asymptotic_limit`):**
   - Formalizes the non-recursive 2-level Chen product encoding `cpe2` (which also satisfies the all-false assignment) proving $`P_2(n) \le 2n + 4\lfloor\sqrt{n}\rfloor + 12\lfloor\sqrt{\lfloor\sqrt{n}\rfloor + 1}\rfloor + 16`$ for all $n \ge 1$.
   - Combined with Main Theorem 1, proves the exact two-sided asymptotic limit $`\lim_{n \to \infty} (P_2(n) - 2n) / \sqrt{n} = 4`$ (`Filter.Tendsto`).

3. **Main Theorem 2 — Unconditional Negative Resolution of Kučera–Savický–Vorel Question 7.1 & Self-Contained 3-CNF Companion (`meA_isAmoEnc`, `meA_isPropComplete`, `meA_asymptotic_ub`, `ksv2019_strict_separation`):**
   - Combining Main Theorem 1 directly with Krapivin–Przybocki–Subercaseaux's input-propagation-complete 3-CNF construction (SAT 2026, Theorem 1: $`2n + 2\sqrt{2n} + O(n^{1/3})`$ clauses) already proves asymptotically that for all sufficiently large $n$, the set of minimal input-propagation-complete CNF encodings of $\mathsf{AtMostOne}(x_1,\dots,x_n)$ contains no 2-CNF formula.
   - To keep the Lean 4 formalization completely self-contained without external upper-bound axioms, obtain explicit finite separation thresholds, and witness non-full propagation completeness, Appendix A (`TwoCnfAmo/Separation.lean`) formalizes the non-recursive explicit-constant companion $`\mathrm{ME}_{\mathrm{A}}(n)`$ ($`p = \lceil n^{1/6}\rceil + 2`$, $`q = \lfloor\sqrt{n / \binom{p}{2}}\rfloor + 1`$, inner 1-level product `amoi1Part` of $\le 2q + 6\lfloor\sqrt{q}\rfloor$ clauses, and Sinz `AtMost_2(p)` of $\le 5p - 10$ clauses). It proves verbatim input propagation completeness (`IsPropComplete`, SAT 2026 Def. 6 / Kučera–Savický–Vorel Def. 2.4, quantified over input literals $`\mathrm{lit}(X)`$), the explicit upper bound $`\lvert \mathrm{ME}_{\mathrm{A}}(n) \rvert \le 2n + 2\sqrt{2n} + 51\lceil n^{1/6}\rceil^2`$ for all $n \ge 1$, and lookup-free strict separation $`\lvert \mathrm{ME}_{\mathrm{A}}(n) \rvert < P_2(n)`$ for all $n \ge 4{,}826{,}810 = 13^6 + 1$ (sharp computational crossover: $`N_0 = 417{,}962`$ for Lean's `floor-sqrt+1` inner grid and $`446{,}892`$ for `ceil-sqrt`).

4. **Classical Ternary-Majority Uniqueness Corollary (`no_two_cnf_atMostK`):**
   - Following the classical characterization of 2-CNF (bijunctive) functions by coordinatewise ternary majority closure (Schaefer, STOC 1978; Creignou, Khanna, and Sudan, SIAM 2001; Crama and Hammer, *Boolean Functions*, 2011, Theorem 11.5 in the dual 2-DNF form obtained by negation), and noting that existential projection over auxiliary variables preserves majority closure, we formalize the immediate corollary that for all $2 \le k < \lvert X \rvert$, no width $\le 2$ CNF encodes $`\mathsf{AtMost}_k(X)`$.

5. **Independent Work:**
   - Shortly after `v1.0.0` of this work (December 2, 2026; [`10.5281/zenodo.24735245`](https://doi.org/10.5281/zenodo.24735245)), Linh V. H. Le independently resolved the Krapivin–Przybocki–Subercaseaux Section 6 conjecture (first released December 4, 2026, roughly 66 hours later; Concept DOI [`10.5281/zenodo.24845262`](https://doi.org/10.5281/zenodo.24845262), HexagonMath [`2612.00621`](https://hexagonmath.org/abs/2612.00621)), establishing the lower bound $`2n + 4\sqrt{n} - \ln n - 51`$ (and $`2n + (4 - \varepsilon)\sqrt{n} - C_\varepsilon`$), compared with our tighter $`2n + 4\sqrt{n} - O(1)`$ ($`2n + \mathrm{potH}(n) - 9 > 2n + 4\sqrt{n} - 12`$) bound.

6. **Explicit Open Boundaries Retained:**
   - **Lower-order term in $`P_2(n)`$:** The gap between $-9$ (more tightly $`\mathrm{potH}(n) - 4\sqrt{n} - 9`$) and $+O(n^{1/4})$ in $`P_2(n) - (2n + 4\sqrt{n})`$ remains open.
   - **3-CNF and unrestricted-width CNF:** Closing the leading $\sqrt{n}$-coefficient gap $`c \in [1, 2\sqrt{2}]`$ between Krapivin–Przybocki–Subercaseaux Theorem 2 ($`2n + \sqrt{n+1} - 2`$) and Theorem 1 ($`2n + 2\sqrt{2n} + O(n^{1/3})`$) / disjunctive-grid variants remains open.
   - **Finite crossover & full propagation completeness over $X \cup Y$:** Determining the minimal crossover $`n_{\min} \le 417{,}962`$ and whether fully propagation-complete (quantified over $X \cup Y$, which fails for $`\mathrm{ME}_{\mathrm{A}}`$ as witnessed at $`z_0 = \top`$ for $`p=3, q=6, n=80`$) 3-CNF encodings also beat all 2-CNF encodings remain open.

---

## 2. Repository Layout

| Path | Lines | Thms | Scope |
| :--- | ---: | ---: | :--- |
| `TwoCnfAmo.lean` | 82 | 1 | Barrel entry & `main_two_cnf_amo_summary` |
| `TwoCnfAmo/Model.lean` | 663 | 41 | Flat `Var := ℕ` model, `cnf2_to_formula2`, 2-SAT completeness, Step 1, majority cor. |
| `TwoCnfAmo/Reduction.lean` | 892 | 19 | Literal substitution, Steps 2–5, `psi_acyclic`, `davis_putnam_degree`, `P2_step_recurrence` |
| `TwoCnfAmo/Potential.lean` | 629 | 29 | Base cases, `potH`, Main Theorem 1, `cpe2`, Main Theorem 3 (exact limit `= 4`) |
| `TwoCnfAmo/Separation.lean` | 1,417 | 42 | Verbatim Input-PC, `sinzAmoiCNF`/`sinzAmoCNF`/`sinzAtMost2CNF`, `meA`, Main Theorem 2 |
| `scripts/check_axioms.lean` | 60 | — | `#print axioms` audit over 43 principal theorems |
| `verify/two_cnf_amo_verify.py` | 1,385 | — | 100% pure-stdlib exact integer/Boolean verification engine (`max_abs_error = 0`) |
| `verify/run_verify.py` & `verify/test_two_cnf_amo_verify.py` | 260 | — | Standalone zero-dependency CLI runner & 20 `pytest` checks |
| `paper/Main.tex` | — | — | Self-contained full-proof manuscript (`v1.1.0`), AI disclosure, & open boundaries |

*(Total standalone Lean library: `3,601` lines across the 4 implementation modules plus the `82`-line barrel `TwoCnfAmo.lean`, totaling `3,683` lines and `132` source `theorem` declarations [`124` bare + `8` `@[simp]`] in independent namespace `TwoCnfAmo`. All `.lean` and `verify/` files are byte-identical to `v1.0.0`.)*

---

## 3. Quick Reproduction

### Lean 4.36.0 Kernel and Axiom Verification
Requires [elan / Lean 4.36.0](https://github.com/leanprover/elan) matching `lean-toolchain` and pinned Mathlib4 (`lake-manifest.json`):
```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```
All `43` audited principal theorems depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry` placeholders, zero proof linter warnings, and zero custom or `native_decide` axioms.

### Pure-Stdlib Python Exact Verification
Requires only **Python 3.10+ standard library** (`verify/run_verify.py` has **zero external dependencies**; `pytest` is used only to run the 20 test cases in `verify/test_two_cnf_amo_verify.py`). Certifies `pot_h(n)` up to `100,000`, DP recurrence up to `2,000`, `448` concrete 2-CNF encodings across `7` families (`n = 1..64`), `23` concrete `ME_A` instances (`363` exhaustive verbatim input-propagation-complete partial states and the non-full-PC auxiliary witness at `z_0 = True`), exact sharp crossover thresholds (`417,962` / `446,892`) and Lean tail (`4,826,810`), the ternary majority barrier (`64` clause tuples and `55` `(n, k)` pairs), `24` adversarial Steps 1–3 cases, and `34` regular-form instances covering Step 3a DAG-acyclicity, `336` Step 3b Davis–Putnam checks, `291` Step 4 source deletions, and `34` Step 5 `I_v` disjoint-incidence checks (`max_abs_error == "0"`):
```bash
python verify/run_verify.py
pytest verify/test_two_cnf_amo_verify.py -v
```

### Manuscript Compilation
```bash
pdflatex paper/Main.tex
pdflatex paper/Main.tex
```

---

## 4. AI-Assistance and Methodology Disclosure

In the interest of complete scholarly transparency regarding attribution: exploratory proof design (including the source-peeling recurrence and piecewise potential construction), the Lean 4.36.0 + Mathlib4 formalization, the pure-stdlib Python verification scripts, and the drafting of the manuscript text (`paper/Main.tex`) were predominantly AI-assisted under the direction of the author. The human author selected the Section 6 conjecture from Krapivin, Przybocki, and Subercaseaux (SAT 2026 / `arXiv:2603.28954v2`) and Question 7.1 from Kučera, Savický, and Vorel (*TCS* 2019), defined mathematical soundness standards and verification constraints, audited every exported theorem statement, definition convention (input propagation completeness over `lit(X)` vs. full propagation completeness over `X ∪ Y`, primary-source numbering, attribution of Schaefer 1978, Creignou–Khanna–Sudan 2001, and Crama–Hammer 2011, and citation of Le 2026), and open-problem boundary against primary sources, and enforced strict kernel and publication review throughout. Every formal theorem and lemma in `TwoCnfAmo/` is independently and deterministically typechecked by the Lean 4.36.0 kernel (against `mathlib4 v4.36.0` using only `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s), and every finite checkpoint is certified by the standalone pure-stdlib Python verification suite (`max_abs_error = 0`).

---

## 5. Citation & Contact

- **Repository:** `https://github.com/kpcpark/two-cnf-amo-lower-bound`
- **Concept DOI (all versions):** `https://doi.org/10.5281/zenodo.24735244`
- **Version DOI (`v1.1.0`):** `https://doi.org/10.5281/zenodo.25669215` (initial `v1.0.0`: `https://doi.org/10.5281/zenodo.24735245`)
- **Primary Open-Problem Sources:**
  - Andrew Krapivin, Benjamin Przybocki, and Bernardo Subercaseaux, *Near-Optimal Encodings of Cardinality Constraints* (SAT 2026, LIPIcs Vol. 377, pp. 23:1–23:17, `10.4230/LIPIcs.SAT.2026.23`; full version `arXiv:2603.28954v2`), Section 6 Conjecture.
  - Petr Kučera, Petr Savický, and Vojtěch Vorel, *A lower bound on CNF encodings of the at-most-one constraint* (*Theor. Comput. Sci.* **762**, 2019, pp. 51–73, `10.1016/j.tcs.2018.09.003`, `arXiv:1704.08934v3`), Question 7.1.

```bibtex
@misc{Lee2026TwoCnfAmo,
  author       = {Lee, Yoon-Jong},
  title        = {A Tight $2n + 4\sqrt{n} - O(1)$ Clause Lower Bound for 2-CNF AtMostOne Encodings and Unconditional 3-CNF Propagation-Complete Separation},
  year         = {2026},
  version      = {1.1.0},
  howpublished = {Zenodo preprint and Lean 4 formalization},
  doi          = {10.5281/zenodo.25669215},
  url          = {https://doi.org/10.5281/zenodo.25669215}
}
```

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
