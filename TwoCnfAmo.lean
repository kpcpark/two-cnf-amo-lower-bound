import TwoCnfAmo.Model
import TwoCnfAmo.Reduction
import TwoCnfAmo.Potential
import TwoCnfAmo.Separation

/-!
# TwoCnfAmo

Barrel entry module exporting the standalone Lean 4.36.0 + Mathlib4 formalization
establishing the tight `2n + 4√n - O(1)` clause lower bound for all 2-CNF encodings
of `AtMostOne`, two-sided asymptotic optimality of Chen's product encoding, and the
unconditional 2-CNF vs. 3-CNF propagation-complete separation:

- Andrew Krapivin, Benjamin Przybocki, Bernardo Subercaseaux, *"Near-Optimal Encodings of
  Cardinality Constraints"*, `arXiv:2603.28954v2` (SAT 2026, LIPIcs Vol. 377, pp. 23:1–23:17),
  Section 6 Conjecture (`P_2(n) ≥ 2n + 4√n - o(√n)` for every 2-CNF encoding of `AtMostOne`).
- Petr Kučera, Petr Savický, Vojtěch Vorel, *"A lower bound on CNF encodings of the at-most-one
  constraint"*, *Theor. Comput. Sci.* **762** (2019), pp. 51–73, Question 7.1 asking whether the
  smallest propagation-complete encoding of an antitone 2-CNF function (`AtMostOne`) is always
  2-CNF (unconditionally refuted via the non-recursive Input-PC 3-CNF `meA`).

## Bundled Results
1. **Main Theorem 1 (`P2_potH_lower_bound`, `P2_sq_lower_bound`, `P2_real_lower_bound`,
   `two_cnf_amo_lower_bound`):** for every `n ≥ 1`, `2n + potH n ≤ P2 n + 9`,
   `16n < (P2 n + 12 - 2n)^2`, and `(2 : ℝ)n + 4√n - 12 < (P2 n : ℝ)` for every width-`≤ 2`
   generalized P-encoding and every width-`≤ 2` `CNF` encoding of `AtMostOne` on `n` inputs,
   without propagation-completeness, monotonicity, or auxiliary-minimality assumptions.
2. **Main Theorem 3 (`P2_chen_upper_bound`, `P2_asymptotic_limit`):** non-recursive 2-level
   Chen product encoding proves `P2 n ≤ 2n + 4⌊√n⌋ + 12⌊√(⌊√n⌋ + 1)⌋ + 16` for all `n ≥ 1`,
   establishing `Filter.Tendsto (fun n => ((P2 n : ℝ) - 2n) / √n) Filter.atTop (nhds 4)`.
3. **Main Theorem 2 (`meA_asymptotic_ub`, `ksv2019_strict_separation`):** non-recursive 3-CNF
   `meA n` is a valid, verbatim KPS Def. 2 (over `lit(X)`) propagation-complete encoding of
   `AtMostOne` satisfying `|meA n| ≤ 2n + 2√(2n) + 51 ⌈n^{1/6}⌉^2` for all `n ≥ 1` and
   `|meA n| < P2 n` unconditionally for all `n ≥ 4_826_810` (sharp computational thresholds
   `417,962` for `floor-sqrt+1` `AMOI_1` and `446,892` for `ceil-sqrt` `AMOI_1`).
4. **Formalized Classical Corollary (`no_two_cnf_atMostK`, T. J. Schaefer, STOC 1978 — not novel):**
   for `2 ≤ k < X.card`, no width-`≤ 2` CNF encodes `AtMostK X k` (bijunctive majority-closure
   uniqueness of `k = 1`).

Zero `sorry`, zero custom `axiom`, zero `native_decide`, standard Lean 4 axioms only.
-/

namespace TwoCnfAmo

/-- Top-level conjunction uniting all principal theorems in standalone `TwoCnfAmo`:
    (1) universal `2n + 4√n - 12` 2-CNF lower bound resolving KPS SAT 2026 Section 6,
    (2) non-recursive 2-level Chen upper bound and exact two-sided asymptotic limit `= 4`,
    (3) non-recursive Input-PC 3-CNF `meA` asymptotic bound and unconditional negative
        resolution of KSV 2019 Question 7.1 for all `n ≥ 4_826_810`, and
    (4) formalized classical Schaefer (STOC 1978) bijunctive majority-closure uniqueness
        corollary for `2 ≤ k < |X|` (not novel). -/
theorem main_two_cnf_amo_summary :
    -- (1) Main Theorem 1: Universal integer-potential & real lower bound for all n ≥ 1 and all width-≤ 2 CNFs
    (∀ n : ℕ, 1 ≤ n →
      2 * n + potH n ≤ P2 n + 9 ∧
      2 * n ≤ P2 n + 12 ∧
      16 * n < (P2 n + 12 - 2 * n) ^ 2 ∧
      (2 : ℝ) * n + 4 * Real.sqrt n - 12 < (P2 n : ℝ) ∧
      ∀ (X : Finset Var) (φ : CNF), X.card = n → (∀ c ∈ φ, c.card ≤ 2) → IsAmoEnc X φ →
        2 * n + potH n ≤ φ.card + 9 ∧ (2 : ℝ) * n + 4 * Real.sqrt n - 12 < (φ.card : ℝ)) ∧
    -- (2) Main Theorem 3: Non-recursive 2-level Chen upper bound & exact two-sided asymptotic limit = 4
    ((∀ n : ℕ, P2 n ≤ 2 * n + 4 * Nat.sqrt n + 12 * Nat.sqrt (Nat.sqrt n + 1) + 16) ∧
     Filter.Tendsto (fun n : ℕ => ((P2 n : ℝ) - 2 * (n : ℝ)) / Real.sqrt (n : ℝ))
       Filter.atTop (nhds 4)) ∧
    -- (3) Main Theorem 2: Non-recursive Input-PC 3-CNF ME_A(n) asymptotic bound & KSV 2019 strict separation
    ((∀ n : ℕ, 1 ≤ n →
        ((meA n).card : ℝ) ≤ 2 * (n : ℝ) + 2 * Real.sqrt (2 * (n : ℝ)) + 51 * (ceilRoot6 n : ℝ) ^ 2) ∧
     (∀ n : ℕ, 4_826_810 ≤ n →
        let X := (Finset.range n).image vEdge
        X.card = n ∧ (∀ c ∈ meA n, c.card ≤ 3) ∧
        IsAmoEnc X (meA n) ∧ IsPropComplete X (meA n) ∧ (meA n).card < P2 n)) ∧
    -- (4) Classical Schaefer (STOC 1978) bijunctive majority-closure corollary (not novel): no width-≤ 2 CNF encodes AtMostK for 2 ≤ k < |X|
    (∀ (X : Finset Var) (k : ℕ), 2 ≤ k → k < X.card →
      ∀ (φ : CNF), (∀ c ∈ φ, c.card ≤ 2) → ¬ IsEnc (AtMostK X k) X φ) :=
  ⟨fun _ hn =>
    ⟨P2_potH_lower_bound hn, (P2_sq_lower_bound hn).1, (P2_sq_lower_bound hn).2,
     P2_real_lower_bound hn, fun _ _ hX hw hφ => two_cnf_amo_lower_bound hn hX hw hφ⟩,
   ⟨P2_chen_upper_bound, P2_asymptotic_limit⟩,
   ⟨fun _ hn => meA_asymptotic_ub hn, fun _ hn => ksv2019_strict_separation hn⟩,
   fun _ _ hk hkn φ hw => no_two_cnf_atMostK hk hkn φ hw⟩

end TwoCnfAmo
