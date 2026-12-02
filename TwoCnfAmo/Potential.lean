import TwoCnfAmo.Reduction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# TwoCnfAmo.Potential — Exact Integer Potential, Lower Bound (`> 2n + 4√n - 12`), and Exact Limit `= 4`

Formalizes Step 6 and Main Theorems 1 and 3:
1. Exact base cases `P2 1 ≥ 0`, `P2 2 ≥ 1`, `P2 3 ≥ 3` (via single application of Lemma 2a).
2. Piecewise integer potential `potH : ℕ → ℕ`, monotonicity, `potH n ≤ potH (n - 1) + 1`,
   `potH n ≤ potH (n - d) + 2` (`2 ≤ d ≤ Nat.sqrt n`), and `16 * n < (potH n + 3)^2`.
3. **Main Theorem 1:** `∀ n ≥ 1, 2 * n + potH n ≤ P2 n + 9`, `16 * n < (P2 n + 12 - 2 * n)^2`,
   and `(2 : ℝ) * n + 4 * Real.sqrt n - 12 < (P2 n : ℝ)` (and direct `CNF` width-`≤ 2` form).
4. **Main Theorem 3:** Subtraction-free Sinz `AMO` (`≤ 3 * w`), non-recursive 2-level
   Chen product encoding `CPE_2(n)` (`P2 n ≤ 2n + 4⌊√n⌋ + 12⌊√(⌊√n⌋ + 1)⌋ + 16`), and
   `Filter.Tendsto (fun n : ℕ => ((P2 n : ℝ) - 2 * n) / Real.sqrt n) Filter.atTop (nhds 4)`.
-/

namespace TwoCnfAmo

open Finset

/-! ### 1. Exact Base Cases (`P2 1 ≥ 0`, `P2 2 ≥ 1`, `P2 3 ≥ 3`) -/

theorem P2_one_ge : 0 ≤ P2 1 := Nat.zero_le _

theorem P2_two_ge : 1 ≤ P2 2 := by
  rcases exists_minimizer 2 with ⟨X, φ, hX, hφ, hcard⟩
  by_contra h0
  have hemp : φ = ∅ := Finset.card_eq_zero.mp (by omega)
  rcases Finset.card_eq_two.mp hX with ⟨a, b, hab, rfl⟩
  have hSat : Sat2 (fun _ => true) φ := by rw [hemp]; intro c hc; simp at hc
  have hdisj := hφ.2 a (by simp) b (by simp) hab (fun _ => true) hSat
  simp at hdisj

theorem sum_litDeg_le_two_mul {X : Finset Var} {φ : Formula2} :
    ∑ x ∈ X, litDeg φ (x, false) ≤ 2 * φ.card := by
  classical
  have hswap : ∑ x ∈ X, litDeg φ (x, false) =
      ∑ c ∈ φ, (X.filter (fun x => (x, false) ∈ c)).card := by
    simp only [litDeg, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ c ∈ φ, (X.filter (fun x => (x, false) ∈ c)).card
      ≤ ∑ _c ∈ φ, 2 := Finset.sum_le_sum fun c _ => by
        induction c using Sym2.ind with
        | _ a b =>
          have hsub : X.filter (fun x => (x, false) ∈ s(a, b)) ⊆ {a.1, b.1} := by
            intro x hx
            rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hx).2 with h1 | h2
            · exact Finset.mem_insert.mpr (Or.inl (congrArg Prod.fst h1))
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg Prod.fst h2))
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
    _ = 2 * φ.card := by simp [mul_comm]

theorem P2_three_ge : 3 ≤ P2 3 := by
  rcases exists_minimizer 3 with ⟨X, φ, hX, hφ, hcard⟩
  have hmin : IsMinimal2 X φ := minimizer_isMinimal2 hX hφ hcard
  have hNoPos := minimal_no_pos_input hmin (by omega)
  by_contra hlt3
  have hsum : ∑ x ∈ X, litDeg φ (x, false) ≤ 4 := by
    have := sum_litDeg_le_two_mul (X := X) (φ := φ); omega
  have hex : ∃ x ∈ X, litDeg φ (x, false) ≤ 1 := by
    by_contra hall; push Not at hall
    have hge6 : 6 ≤ ∑ x ∈ X, litDeg φ (x, false) := by
      calc 6 = ∑ _x ∈ X, 2 := by simp [hX]
        _ ≤ ∑ x ∈ X, litDeg φ (x, false) := Finset.sum_le_sum fun x hx => hall x hx
    omega
  rcases hex with ⟨x, hx, hle1⟩
  have hge1 := no_pos_input_litDeg_pos hφ (by omega) hNoPos hx
  rcases single_clause_collapse hφ (by omega) hNoPos hx (by omega) with ⟨φ', hgen', hlt'⟩
  exact absurd (hmin.2 φ' hgen') (by omega)

/-! ### 2. Integer Potential `potH` & Step Transitions -/

def potH (n : ℕ) : ℕ :=
  let k := Nat.sqrt n
  if n = k * k then 4 * k - 1
  else if n < k * k + k then 4 * k
  else if n = k * k + k then 4 * k + 1
  else 4 * k + 2

private theorem sqrt_eq_of_bounds {n k : ℕ} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    Nat.sqrt n = k :=
  (Nat.eq_sqrt.mpr ⟨h1, h2⟩).symm

private theorem potH_small : potH 1 = 3 ∧ potH 2 = 5 ∧ potH 3 = 6 ∧ potH 4 = 7 := by
  have hs1 : Nat.sqrt 1 = 1 := sqrt_eq_of_bounds (by omega) (by omega)
  have hs2 : Nat.sqrt 2 = 1 := sqrt_eq_of_bounds (by omega) (by omega)
  have hs3 : Nat.sqrt 3 = 1 := sqrt_eq_of_bounds (by omega) (by omega)
  have hs4 : Nat.sqrt 4 = 2 := sqrt_eq_of_bounds (by omega) (by omega)
  refine ⟨by unfold potH; rw [hs1]; rfl, by unfold potH; rw [hs2]; rfl,
    by unfold potH; rw [hs3]; rfl, by unfold potH; rw [hs4]; rfl⟩

theorem potH_succ_ge {n : ℕ} (hn : 1 ≤ n) : potH n ≤ potH (n + 1) := by
  set k := Nat.sqrt n
  have hk1 : k * k ≤ n := Nat.sqrt_le n
  have hk2 : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
  have hk_pos : 1 ≤ k := Nat.le_sqrt.mpr (by omega)
  by_cases htop : n + 1 = (k + 1) * (k + 1)
  · have hsk1 : Nat.sqrt (n + 1) = k + 1 := sqrt_eq_of_bounds (by omega) (by nlinarith)
    have hn_gt : k * k + k < n := by nlinarith
    have h1 : potH n = 4 * k + 2 := by
      unfold potH; simp only [show Nat.sqrt n = k from rfl]; split_ifs <;> omega
    have h2 : potH (n + 1) = 4 * (k + 1) - 1 := by
      dsimp only [potH]; rw [hsk1]; split_ifs; omega
    omega
  · have hsk1 : Nat.sqrt (n + 1) = k := sqrt_eq_of_bounds (by omega) (by omega)
    dsimp only [potH]; rw [show Nat.sqrt n = k from rfl, hsk1]; split_ifs <;> omega

theorem potH_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : potH a ≤ potH b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (potH_succ_ge (ha.trans hm))

theorem potH_step1 {n : ℕ} (hn : 4 ≤ n) : potH n ≤ potH (n - 1) + 1 := by
  set m := n - 1
  have hm : 3 ≤ m := by omega
  have hnm : n = m + 1 := by omega
  rw [hnm]
  by_cases hm3 : m = 3
  · rw [hm3]; change potH 4 ≤ potH 3 + 1; have h := potH_small; omega
  · set k := Nat.sqrt m
    have hk1 : k * k ≤ m := Nat.sqrt_le m
    have hk2 : m < (k + 1) * (k + 1) := Nat.lt_succ_sqrt m
    have hk2' : 2 ≤ k := Nat.le_sqrt.mpr (by omega)
    by_cases htop : m + 1 = (k + 1) * (k + 1)
    · have hsk1 : Nat.sqrt (m + 1) = k + 1 := sqrt_eq_of_bounds (by omega) (by nlinarith)
      have hm_gt : k * k + k < m := by nlinarith
      dsimp only [potH]; rw [show Nat.sqrt m = k from rfl, hsk1]; split_ifs <;> omega
    · have hsk1 : Nat.sqrt (m + 1) = k := sqrt_eq_of_bounds (by omega) (by omega)
      dsimp only [potH]; rw [show Nat.sqrt m = k from rfl, hsk1]; split_ifs <;> omega

theorem potH_step_sqrt {n : ℕ} (hn : 4 ≤ n) : potH n ≤ potH (n - Nat.sqrt n) + 2 := by
  set k := Nat.sqrt n
  have hk1 : k * k ≤ n := Nat.sqrt_le n
  have hk2 : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
  have hk2' : 2 ≤ k := Nat.le_sqrt.mpr (by omega)
  have hk1' : 1 ≤ k := by omega
  have hkn : k ≤ n := by nlinarith
  have hsqn : Nat.sqrt n = k := rfl
  by_cases h1 : n = k * k
  · have hm : n - k = (k - 1) * (k - 1) + (k - 1) := by
      zify [hk1', hkn]; nlinarith
    have hsm : Nat.sqrt (n - k) = k - 1 :=
      sqrt_eq_of_bounds (by nlinarith) (by zify [hk1', hkn]; nlinarith)
    have hp1 : potH n = 4 * k - 1 := by
      dsimp only [potH]; rw [hsqn]; split_ifs; omega
    have hp2 : potH (n - k) = 4 * (k - 1) + 1 := by
      dsimp only [potH]; rw [hsm]; split_ifs <;> omega
    omega
  · by_cases h2 : n < k * k + k
    · have hk_lt : k * k < n := by omega
      have hsm : Nat.sqrt (n - k) = k - 1 :=
        sqrt_eq_of_bounds (by zify [hk1', hkn]; nlinarith)
          (by zify [hk1', hkn]; nlinarith)
      have hm_gt : (k - 1) * (k - 1) + (k - 1) < n - k := by
        zify [hk1', hkn]; nlinarith
      have hp1 : potH n = 4 * k := by
        dsimp only [potH]; rw [hsqn]; split_ifs; omega
      have hp2 : potH (n - k) = 4 * (k - 1) + 2 := by
        dsimp only [potH]; rw [hsm]; split_ifs <;> omega
      omega
    · by_cases h3 : n = k * k + k
      · have hm : n - k = k * k := by omega
        have hsm : Nat.sqrt (n - k) = k := sqrt_eq_of_bounds (by omega) (by nlinarith)
        have hp1 : potH n = 4 * k + 1 := by
          dsimp only [potH]; rw [hsqn]; split_ifs; omega
        have hp2 : potH (n - k) = 4 * k - 1 := by
          dsimp only [potH]; rw [hsm]; split_ifs; omega
        omega
      · have hsm : Nat.sqrt (n - k) = k :=
          sqrt_eq_of_bounds (by omega) (by omega)
        have hm_gt : k * k < n - k := by omega
        have hp1 : potH n = 4 * k + 2 := by
          dsimp only [potH]; rw [hsqn]; split_ifs; omega
        have hp2 : 4 * k ≤ potH (n - k) := by
          dsimp only [potH]; rw [hsm]; split_ifs <;> omega
        omega

theorem potH_step_d {n d : ℕ} (hn : 4 ≤ n) (hd : d ≤ Nat.sqrt n) :
    potH n ≤ potH (n - d) + 2 := by
  have hk : Nat.sqrt n < n := by
    have := Nat.sqrt_le n
    have h2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    nlinarith
  exact (potH_step_sqrt hn).trans (Nat.add_le_add_right (potH_mono (by omega) (by omega)) 2)

theorem potH_sq_gt {n : ℕ} (hn : 1 ≤ n) : 16 * n < (potH n + 3) ^ 2 := by
  set k := Nat.sqrt n
  have hk1 : k * k ≤ n := Nat.sqrt_le n
  have hk2 : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
  have hk_pos : 1 ≤ k := Nat.le_sqrt.mpr (by omega)
  have hsqn : Nat.sqrt n = k := rfl
  dsimp only [potH]; rw [hsqn]
  split_ifs
  · have h4 : 4 * k - 1 + 3 = 4 * k + 2 := by omega
    rw [h4]; nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-! ### 3. Main Theorem 1: Universal Lower Bound (`P2 n > 2n + 4√n - 12`) -/

theorem P2_potH_lower_bound {n : ℕ} (hn : 1 ≤ n) : 2 * n + potH n ≤ P2 n + 9 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1; have := potH_small.1; omega
    · by_cases h2 : n = 2
      · subst h2; have := potH_small.2.1; have := P2_two_ge; omega
      · by_cases h3 : n = 3
        · subst h3; have := potH_small.2.2.1; have := P2_three_ge; omega
        · have hn4 : 4 ≤ n := by omega
          rcases P2_step_recurrence hn4 with hstep1 | ⟨d, hd2, hdsq, hstepd⟩
          · have hih := ih (n - 1) (by omega) (by omega)
            have hpot := potH_step1 hn4
            omega
          · have hsq_lt : Nat.sqrt n < n := by
              have := Nat.sqrt_le n
              have : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
              nlinarith
            have hih := ih (n - d) (by omega) (by omega)
            have hpot := potH_step_d hn4 hdsq
            omega

theorem P2_sq_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    2 * n ≤ P2 n + 12 ∧ 16 * n < (P2 n + 12 - 2 * n) ^ 2 := by
  have h1 := P2_potH_lower_bound hn
  have h2 := potH_sq_gt hn
  refine ⟨by omega, h2.trans_le (Nat.pow_le_pow_left (by omega) 2)⟩

theorem P2_real_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) * n + 4 * Real.sqrt n - 12 < (P2 n : ℝ) := by
  rcases P2_sq_lower_bound hn with ⟨hle, hsq⟩
  have hsqR : (16 * n : ℝ) < ((P2 n + 12 - 2 * n : ℕ) : ℝ) ^ 2 := by exact_mod_cast hsq
  have hsub : ((P2 n + 12 - 2 * n : ℕ) : ℝ) = (P2 n : ℝ) + 12 - 2 * (n : ℝ) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hsub] at hsqR
  have hsqrt_sq : (4 * Real.sqrt (n : ℝ)) ^ 2 = 16 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hnn1 : (0 : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by positivity
  have hnn2 : (0 : ℝ) ≤ (P2 n : ℝ) + 12 - 2 * (n : ℝ) := by
    have : (2 * n : ℝ) ≤ (P2 n : ℝ) + 12 := by exact_mod_cast hle
    linarith
  nlinarith

theorem two_cnf_amo_lower_bound {n : ℕ} (hn : 1 ≤ n) {X : Finset Var} {φ : CNF}
    (hX : X.card = n) (hw : ∀ c ∈ φ, c.card ≤ 2) (hφ : IsAmoEnc X φ) :
    2 * n + potH n ≤ φ.card + 9 ∧ (2 : ℝ) * n + 4 * Real.sqrt n - 12 < (φ.card : ℝ) := by
  have hle : P2 n ≤ φ.card := P2_le_cnf hn hX hw (isAmoEnc_to_isGenPEnc hφ)
  have h1 := P2_potH_lower_bound hn
  have h2 := P2_real_lower_bound hn
  have hleR : (P2 n : ℝ) ≤ (φ.card : ℝ) := by exact_mod_cast hle
  exact ⟨by omega, h2.trans_le hleR⟩

/-! ### 4. Main Theorem 3: Non-Recursive 2-Level Chen `CPE_2(n)` & Exact Asymptotic Limit `= 4` -/

def tagVar (t k : ℕ) : ℕ := 16 * k + t

theorem tagVar_inj {t1 t2 k1 k2 : ℕ} (ht1 : t1 < 16) (ht2 : t2 < 16)
    (h : tagVar t1 k1 = tagVar t2 k2) : t1 = t2 ∧ k1 = k2 := by
  dsimp only [tagVar] at h; omega

theorem tagVar_mod {t k : ℕ} (ht : t < 16) : tagVar t k % 16 = t := by
  dsimp only [tagVar]; omega

theorem tagVar_div {t k : ℕ} (ht : t < 16) : tagVar t k / 16 = k := by
  dsimp only [tagVar]; omega

/-- Subtraction-free Sinz sequential counter `AMO` on `m` variables `tagVar tx 0 .. tagVar tx (m-1)`
    using auxiliaries `tagVar ts 0 .. tagVar ts (m-2)`. Unconditionally `≤ 3 * m`. -/
def sinzAmo2 (tx ts m : ℕ) : Formula2 :=
  if m ≤ 1 then ∅
  else
    {s((tagVar tx 0, false), (tagVar ts 0, true)),
     s((tagVar tx (m - 1), false), (tagVar ts (m - 2), false))} ∪
    (Finset.Ico 1 (m - 1)).biUnion (fun i =>
      {s((tagVar tx i, false), (tagVar ts i, true)),
       s((tagVar ts (i - 1), false), (tagVar ts i, true)),
       s((tagVar tx i, false), (tagVar ts (i - 1), false))})

theorem sinzAmo2_card_le (tx ts m : ℕ) : (sinzAmo2 tx ts m).card ≤ 3 * m := by
  unfold sinzAmo2
  split_ifs with hm
  · simp
  · have h1 : ({s((tagVar tx 0, false), (tagVar ts 0, true)),
        s((tagVar tx (m - 1), false), (tagVar ts (m - 2), false))} : Formula2).card ≤ 2 :=
      Finset.card_le_two
    have h2 : ((Finset.Ico 1 (m - 1)).biUnion (fun i =>
        ({s((tagVar tx i, false), (tagVar ts i, true)),
          s((tagVar ts (i - 1), false), (tagVar ts i, true)),
          s((tagVar tx i, false), (tagVar ts (i - 1), false))} : Formula2))).card ≤
        3 * (m - 2) := by
      calc _ ≤ ∑ i ∈ Finset.Ico 1 (m - 1),
              ({s((tagVar tx i, false), (tagVar ts i, true)),
                s((tagVar ts (i - 1), false), (tagVar ts i, true)),
                s((tagVar tx i, false), (tagVar ts (i - 1), false))} : Formula2).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.Ico 1 (m - 1), 3 := Finset.sum_le_sum fun _ _ => Finset.card_le_three
        _ = 3 * (m - 2) := by simp [Nat.card_Ico]; omega
    exact (Finset.card_union_le _ _).trans (by omega)

theorem sinzAmo2_pair_false {tx ts m : ℕ} {σ : Var → Bool}
    (hSat : Sat2 σ (sinzAmo2 tx ts m)) {i j : ℕ} (hij : i < j) (hjm : j < m) :
    σ (tagVar tx i) = false ∨ σ (tagVar tx j) = false := by
  by_contra hcontra; push Not at hcontra
  have hiT : σ (tagVar tx i) = true := by cases h : σ (tagVar tx i) <;> simp_all
  have hjT : σ (tagVar tx j) = true := by cases h : σ (tagVar tx j) <;> simp_all
  have hm2 : ¬ m ≤ 1 := by omega
  have hmem_head : s((tagVar tx 0, false), (tagVar ts 0, true)) ∈ sinzAmo2 tx ts m := by
    unfold sinzAmo2; rw [ite_eq_right hm2]; simp
  have hmem_tail : s((tagVar tx (m - 1), false), (tagVar ts (m - 2), false)) ∈ sinzAmo2 tx ts m := by
    unfold sinzAmo2; rw [ite_eq_right hm2]; simp
  have hmem_mid : ∀ k ∈ Finset.Ico 1 (m - 1),
      s((tagVar tx k, false), (tagVar ts k, true)) ∈ sinzAmo2 tx ts m ∧
      s((tagVar ts (k - 1), false), (tagVar ts k, true)) ∈ sinzAmo2 tx ts m ∧
      s((tagVar tx k, false), (tagVar ts (k - 1), false)) ∈ sinzAmo2 tx ts m := by
    intro k hk; unfold sinzAmo2; rw [ite_eq_right hm2]
    refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩),
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩),
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩)⟩
  have hprop : ∀ k, i ≤ k → k ≤ m - 2 → σ (tagVar ts k) = true := by
    intro k hik hkm
    induction k with
    | zero =>
      have hi0 : i = 0 := by omega
      have hs := (satClause2_mk).mp (hSat _ hmem_head)
      rw [hi0] at hiT; simpa [hiT] using hs
    | succ k ih =>
      by_cases hki : i = k + 1
      · have hs := (satClause2_mk).mp (hSat _ (hmem_mid (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1)
        rw [hki] at hiT; simpa [hiT] using hs
      · have hprev : σ (tagVar ts k) = true := ih (by omega) (by omega)
        have hs := (satClause2_mk).mp (hSat _ (hmem_mid (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2.1)
        simpa [hprev] using hs
  have hsj : σ (tagVar ts (j - 1)) = true := hprop (j - 1) (by omega) (by omega)
  by_cases hjend : j = m - 1
  · have hs := (satClause2_mk).mp (hSat _ hmem_tail)
    have hjm2 : j - 1 = m - 2 := by omega
    rw [hjend] at hjT; rw [hjm2] at hsj; simp [hjT, hsj] at hs
  · have hs := (satClause2_mk).mp (hSat _ (hmem_mid j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2.2)
    simp [hjT, hsj] at hs

theorem sinzAmo2_sat_of_indicator {tx ts m r : ℕ} {σ : Var → Bool}
    (hx : ∀ k, σ (tagVar tx k) = decide (k = r))
    (hs : ∀ k, σ (tagVar ts k) = decide (r ≤ k)) :
    Sat2 σ (sinzAmo2 tx ts m) := by
  unfold sinzAmo2
  split_ifs with hm
  · intro c hc; simp at hc
  · intro c hc
    rcases Finset.mem_union.mp hc with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · rw [satClause2_mk]; simp only [evalLit_neg_var, evalLit_pos, hx, hs]
        by_cases h0 : 0 = r <;> simp [h0]
      · rw [Finset.mem_singleton.mp h1', satClause2_mk]; simp only [evalLit_neg_var, hx, hs]
        by_cases hlast : m - 1 = r
        · right; simp; omega
        · left; simp [hlast]
    · rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hci⟩
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      rcases Finset.mem_insert.mp hci with rfl | hci'
      · rw [satClause2_mk]; simp only [evalLit_neg_var, evalLit_pos, hx, hs]
        by_cases hir : i = r <;> simp [hir]
      · rcases Finset.mem_insert.mp hci' with rfl | hci''
        · rw [satClause2_mk]; simp only [evalLit_neg_var, evalLit_pos, hs]
          by_cases hle : r ≤ i - 1
          · right; simp; omega
          · left; simp [hle]
        · rw [Finset.mem_singleton.mp hci'', satClause2_mk]; simp only [evalLit_neg_var, hx, hs]
          by_cases hir : i = r
          · right; simp; omega
          · left; simp [hir]

def grid2 (tx tr tc n q : ℕ) : Formula2 :=
  (Finset.range n).biUnion (fun i =>
    {s((tagVar tx i, false), (tagVar tr (i / q), true)),
     s((tagVar tx i, false), (tagVar tc (i % q), true))})

theorem grid2_card_le (tx tr tc n q : ℕ) : (grid2 tx tr tc n q).card ≤ 2 * n := by
  calc (grid2 tx tr tc n q).card
      ≤ ∑ i ∈ Finset.range n,
          ({s((tagVar tx i, false), (tagVar tr (i / q), true)),
            s((tagVar tx i, false), (tagVar tc (i % q), true))} : Formula2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range n, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * n := by simp [mul_comm]

theorem grid2_implies {tx tr tc n q : ℕ} {σ : Var → Bool}
    (hSat : Sat2 σ (grid2 tx tr tc n q)) {i : ℕ} (hi : i < n) (hxT : σ (tagVar tx i) = true) :
    σ (tagVar tr (i / q)) = true ∧ σ (tagVar tc (i % q)) = true := by
  have h1 : s((tagVar tx i, false), (tagVar tr (i / q), true)) ∈ grid2 tx tr tc n q :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, by simp⟩
  have h2 : s((tagVar tx i, false), (tagVar tc (i % q), true)) ∈ grid2 tx tr tc n q :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, by simp⟩
  exact ⟨by simpa [hxT] using (satClause2_mk).mp (hSat _ h1),
         by simpa [hxT] using (satClause2_mk).mp (hSat _ h2)⟩

theorem grid2_sat_of_indicator {tx tr tc n q r : ℕ} {σ : Var → Bool}
    (hx : ∀ k, σ (tagVar tx k) = decide (k = r))
    (hr : ∀ k, σ (tagVar tr k) = decide (k = r / q))
    (hc : ∀ k, σ (tagVar tc k) = decide (k = r % q)) :
    Sat2 σ (grid2 tx tr tc n q) := by
  intro c hcm
  rcases Finset.mem_biUnion.mp hcm with ⟨i, _, hci⟩
  rcases Finset.mem_insert.mp hci with rfl | hci'
  · rw [satClause2_mk]; simp only [evalLit_neg_var, evalLit_pos, hx, hr]
    by_cases hir : i = r <;> simp [hir]
  · rw [Finset.mem_singleton.mp hci', satClause2_mk]; simp only [evalLit_neg_var, evalLit_pos, hx, hc]
    by_cases hir : i = r <;> simp [hir]

/-- Non-recursive 2-level Chen Product Encoding `CPE_2(n)` on input set `(range n).image (tagVar 0)`. -/
def cpe2 (n : ℕ) : Formula2 :=
  let s := Nat.sqrt n + 1
  let w := Nat.sqrt s + 1
  grid2 0 1 2 n s ∪
  grid2 1 3 4 s w ∪ sinzAmo2 3 5 w ∪ sinzAmo2 4 6 w ∪
  grid2 2 7 8 s w ∪ sinzAmo2 7 9 w ∪ sinzAmo2 8 10 w

theorem cpe2_card_le (n : ℕ) :
    (cpe2 n).card ≤ 2 * n + 4 * Nat.sqrt n + 12 * Nat.sqrt (Nat.sqrt n + 1) + 16 := by
  dsimp only [cpe2]
  set s := Nat.sqrt n + 1
  set w := Nat.sqrt s + 1
  have h0 := grid2_card_le 0 1 2 n s
  have h1 := grid2_card_le 1 3 4 s w
  have h2 := sinzAmo2_card_le 3 5 w
  have h3 := sinzAmo2_card_le 4 6 w
  have h4 := grid2_card_le 2 7 8 s w
  have h5 := sinzAmo2_card_le 7 9 w
  have h6 := sinzAmo2_card_le 8 10 w
  have hu : ∀ a b : Formula2, (a ∪ b).card ≤ a.card + b.card := Finset.card_union_le
  have hle1 := hu (grid2 0 1 2 n s ∪ grid2 1 3 4 s w ∪ sinzAmo2 3 5 w ∪ sinzAmo2 4 6 w ∪
    grid2 2 7 8 s w ∪ sinzAmo2 7 9 w) (sinzAmo2 8 10 w)
  have hle2 := hu (grid2 0 1 2 n s ∪ grid2 1 3 4 s w ∪ sinzAmo2 3 5 w ∪ sinzAmo2 4 6 w ∪
    grid2 2 7 8 s w) (sinzAmo2 7 9 w)
  have hle3 := hu (grid2 0 1 2 n s ∪ grid2 1 3 4 s w ∪ sinzAmo2 3 5 w ∪ sinzAmo2 4 6 w)
    (grid2 2 7 8 s w)
  have hle4 := hu (grid2 0 1 2 n s ∪ grid2 1 3 4 s w ∪ sinzAmo2 3 5 w) (sinzAmo2 4 6 w)
  have hle5 := hu (grid2 0 1 2 n s ∪ grid2 1 3 4 s w) (sinzAmo2 3 5 w)
  have hle6 := hu (grid2 0 1 2 n s) (grid2 1 3 4 s w)
  omega

theorem cpe2_isGenPEnc2 (n : ℕ) :
    IsGenPEnc2 ((Finset.range n).image (tagVar 0)) (cpe2 n) := by
  set s := Nat.sqrt n + 1
  set w := Nat.sqrt s + 1
  have hs_pos : 0 < s := Nat.succ_pos _
  have hw_pos : 0 < w := Nat.succ_pos _
  have hns : n < s * s := Nat.lt_succ_sqrt n
  have hsw : s < w * w := Nat.lt_succ_sqrt s
  have hdiv_lt : ∀ {m b : ℕ}, 0 < b → m < b * b → m / b < b := fun hb hm =>
    (Nat.div_lt_iff_lt_mul hb).mpr hm
  refine ⟨fun x hx => ?_, fun x hx y hy hxy σ hSat => ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    let r := i / s
    let c := i % s
    let σ : Var → Bool := fun v =>
      match v % 16 with
      | 0 => decide (v / 16 = i)
      | 1 => decide (v / 16 = r)
      | 2 => decide (v / 16 = c)
      | 3 => decide (v / 16 = r / w)
      | 4 => decide (v / 16 = r % w)
      | 5 => decide (r / w ≤ v / 16)
      | 6 => decide (r % w ≤ v / 16)
      | 7 => decide (v / 16 = c / w)
      | 8 => decide (v / 16 = c % w)
      | 9 => decide (c / w ≤ v / 16)
      | 10 => decide (c % w ≤ v / 16)
      | _ => false
    have htag0 : ∀ k, σ (tagVar 0 k) = decide (k = i) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have htag1 : ∀ k, σ (tagVar 1 k) = decide (k = r) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have htag2 : ∀ k, σ (tagVar 2 k) = decide (k = c) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have htag3 : ∀ k, σ (tagVar 3 k) = decide (k = r / w) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have htag4 : ∀ k, σ (tagVar 4 k) = decide (k = r % w) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have htag5 : ∀ k, σ (tagVar 5 k) = decide (r / w ≤ k) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have htag6 : ∀ k, σ (tagVar 6 k) = decide (r % w ≤ k) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have htag7 : ∀ k, σ (tagVar 7 k) = decide (k = c / w) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have htag8 : ∀ k, σ (tagVar 8 k) = decide (k = c % w) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have htag9 : ∀ k, σ (tagVar 9 k) = decide (c / w ≤ k) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have htag10 : ∀ k, σ (tagVar 10 k) = decide (c % w ≤ k) := fun k => by dsimp only [σ]; rw [tagVar_mod (by omega), tagVar_div (by omega)]; rfl
    have hSat0 := grid2_sat_of_indicator (n := n) (q := s) (r := i) htag0 htag1 htag2
    have hSat1 := grid2_sat_of_indicator (n := s) (q := w) (r := r) htag1 htag3 htag4
    have hSat2 := sinzAmo2_sat_of_indicator (m := w) (r := r / w) htag3 htag5
    have hSat3 := sinzAmo2_sat_of_indicator (m := w) (r := r % w) htag4 htag6
    have hSat4 := grid2_sat_of_indicator (n := s) (q := w) (r := c) htag2 htag7 htag8
    have hSat5 := sinzAmo2_sat_of_indicator (m := w) (r := c / w) htag7 htag9
    have hSat6 := sinzAmo2_sat_of_indicator (m := w) (r := c % w) htag8 htag10
    refine ⟨σ, ?_, by simpa using htag0 i⟩
    intro cl hcl
    unfold cpe2 at hcl
    simp only [Finset.mem_union] at hcl
    rcases hcl with (((((hc0 | hc1) | hc2) | hc3) | hc4) | hc5) | hc6
    · exact hSat0 cl hc0
    · exact hSat1 cl hc1
    · exact hSat2 cl hc2
    · exact hSat3 cl hc3
    · exact hSat4 cl hc4
    · exact hSat5 cl hc5
    · exact hSat6 cl hc6
  · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hin : i < n := Finset.mem_range.mp hi
    have hjn : j < n := Finset.mem_range.mp hj
    have hij : i ≠ j := fun h => hxy (congrArg (tagVar 0) h)
    have hSub : ∀ (φ1 : Formula2), φ1 ⊆ cpe2 n → Sat2 σ φ1 := fun φ1 hsub c hc => hSat c (hsub hc)
    have hS0 : Sat2 σ (grid2 0 1 2 n s) := hSub _ (by
      intro c hc; unfold cpe2; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))))
    have hS1 : Sat2 σ (grid2 1 3 4 s w) := hSub _ (by
      intro c hc; unfold cpe2; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
    have hS2 : Sat2 σ (sinzAmo2 3 5 w) := hSub _ (by
      intro c hc; unfold cpe2; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
    have hS3 : Sat2 σ (sinzAmo2 4 6 w) := hSub _ (by
      intro c hc; unfold cpe2; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hc))))
    have hS4 : Sat2 σ (grid2 2 7 8 s w) := hSub _ (by
      intro c hc; unfold cpe2; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hc)))
    have hS5 : Sat2 σ (sinzAmo2 7 9 w) := hSub _ (by
      intro c hc; unfold cpe2; simp only [Finset.mem_union]; exact Or.inl (Or.inr hc))
    have hS6 : Sat2 σ (sinzAmo2 8 10 w) := hSub _ (by
      intro c hc; unfold cpe2; simp only [Finset.mem_union]; exact Or.inr hc)
    by_contra hcontra; push Not at hcontra
    have hiT : σ (tagVar 0 i) = true := by cases h : σ (tagVar 0 i) <;> simp_all
    have hjT : σ (tagVar 0 j) = true := by cases h : σ (tagVar 0 j) <;> simp_all
    have hgi := grid2_implies hS0 hin hiT
    have hgj := grid2_implies hS0 hjn hjT
    have hsinz_ne : ∀ {tx ts m : ℕ} (hS : Sat2 σ (sinzAmo2 tx ts m)) {a b : ℕ},
        a ≠ b → a < m → b < m → σ (tagVar tx a) = true → σ (tagVar tx b) = true → False := by
      intro tx ts m hS a b hab ham hbm haT hbT
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · rcases sinzAmo2_pair_false hS hlt hbm with h1 | h2 <;> simp_all
      · rcases sinzAmo2_pair_false hS hgt ham with h1 | h2 <;> simp_all
    have hpair_step : ∀ {tx tr tc trs tcs : ℕ},
        Sat2 σ (grid2 tx tr tc s w) → Sat2 σ (sinzAmo2 tr trs w) → Sat2 σ (sinzAmo2 tc tcs w) →
        ∀ {a b : ℕ}, a ≠ b → a < s → b < s → σ (tagVar tx a) = true → σ (tagVar tx b) = true → False := by
      intro tx tr tc trs tcs hG hSr hSc a b hab has hbs haT hbT
      have hga := grid2_implies hG has haT
      have hgb := grid2_implies hG hbs hbT
      by_cases hd : a / w = b / w
      · have hm : a % w ≠ b % w := fun h => hab (by
          have ha := Nat.div_add_mod a w; have hb := Nat.div_add_mod b w; rw [hd, h] at ha; omega)
        exact hsinz_ne hSc hm (Nat.mod_lt a hw_pos) (Nat.mod_lt b hw_pos) hga.2 hgb.2
      · exact hsinz_ne hSr hd (hdiv_lt hw_pos (has.trans hsw)) (hdiv_lt hw_pos (hbs.trans hsw)) hga.1 hgb.1
    by_cases hd : i / s = j / s
    · have hm : i % s ≠ j % s := fun h => hij (by
        have hi := Nat.div_add_mod i s; have hj := Nat.div_add_mod j s; rw [hd, h] at hi; omega)
      exact hpair_step hS4 hS5 hS6 hm (Nat.mod_lt i hs_pos) (Nat.mod_lt j hs_pos) hgi.2 hgj.2
    · exact hpair_step hS1 hS2 hS3 hd (hdiv_lt hs_pos (hin.trans hns)) (hdiv_lt hs_pos (hjn.trans hns)) hgi.1 hgj.1

theorem P2_chen_upper_bound (n : ℕ) :
    P2 n ≤ 2 * n + 4 * Nat.sqrt n + 12 * Nat.sqrt (Nat.sqrt n + 1) + 16 := by
  have hXcard : ((Finset.range n).image (tagVar 0)).card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => (tagVar_inj (by omega) (by omega) h).2),
        Finset.card_range]
  exact (P2_le hXcard (cpe2_isGenPEnc2 n)).trans (cpe2_card_le n)

theorem P2_asymptotic_limit :
    Filter.Tendsto (fun n : ℕ => ((P2 n : ℝ) - 2 * (n : ℝ)) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 4) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_gt (40 / ε) with ⟨M, hM⟩
  refine ⟨max 1 (M ^ 4 + 1), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ^ 4 < n := Nat.lt_of_succ_le (le_trans (le_max_right _ _) hn)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hsn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    simpa using Real.sqrt_le_sqrt this
  set q := Real.sqrt (Real.sqrt (n : ℝ))
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hsn_pos
  have hq_ge1 : (1 : ℝ) ≤ q := by simpa [q] using Real.sqrt_le_sqrt hsn_ge1
  have hq_sq : q * q = Real.sqrt (n : ℝ) := Real.mul_self_sqrt hsn_pos.le
  have hq_gtM : (M : ℝ) < q := by
    have h1 : ((M : ℝ) ^ 2) ^ 2 < (n : ℝ) := by
      have : (M ^ 4 : ℝ) < (n : ℝ) := by exact_mod_cast hnM
      linarith
    have h2 : (M : ℝ) ^ 2 < Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (((M : ℝ) ^ 2) ^ 2) < Real.sqrt (n : ℝ) :=
        Real.sqrt_lt_sqrt (by positivity) h1
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2)] using hsq
    have h3 : Real.sqrt ((M : ℝ) ^ 2) < q := Real.sqrt_lt_sqrt (by positivity) h2
    simpa [Real.sqrt_sq (Nat.cast_nonneg M)] using h3
  have h40 : 40 / q < ε := by
    have hMpos : (0 : ℝ) < q := hq_pos
    have h1 : 40 / ε < q := hM.trans hq_gtM
    rw [div_lt_iff₀ hMpos]
    have h2 : 40 < q * ε := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    linarith
  have hlb : (2 : ℝ) * n + 4 * Real.sqrt (n : ℝ) - 12 < (P2 n : ℝ) := P2_real_lower_bound hn1
  have hub_nat := P2_chen_upper_bound n
  have hnat_sq1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h : ((Nat.sqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have := Nat.sqrt_le n; exact_mod_cast (by nlinarith : Nat.sqrt n ^ 2 ≤ n)
    have h2 := Real.sqrt_le_sqrt h
    simpa [Real.sqrt_sq (Nat.cast_nonneg _)] using h2
  have hnat_sq2 : (Nat.sqrt (Nat.sqrt n + 1) : ℝ) ≤ 2 * q := by
    have h1 : ((Nat.sqrt (Nat.sqrt n + 1) : ℝ)) ^ 2 ≤ Real.sqrt (n : ℝ) + 1 := by
      have h0 : (Nat.sqrt (Nat.sqrt n + 1)) ^ 2 ≤ Nat.sqrt n + 1 := by
        have := Nat.sqrt_le (Nat.sqrt n + 1); nlinarith
      have h0R : ((Nat.sqrt (Nat.sqrt n + 1) : ℝ)) ^ 2 ≤ (Nat.sqrt n : ℝ) + 1 := by exact_mod_cast h0
      linarith
    have h2 : Real.sqrt (n : ℝ) + 1 ≤ (2 * q) ^ 2 := by nlinarith
    have h3 : (Nat.sqrt (Nat.sqrt n + 1) : ℝ) ^ 2 ≤ (2 * q) ^ 2 := h1.trans h2
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (Nat.sqrt n + 1))]
  have hub : (P2 n : ℝ) - 2 * (n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) + 40 * q := by
    have hubR : (P2 n : ℝ) ≤ 2 * (n : ℝ) + 4 * (Nat.sqrt n : ℝ) +
        12 * (Nat.sqrt (Nat.sqrt n + 1) : ℝ) + 16 := by exact_mod_cast hub_nat
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hstep : -(40 / q) < ((P2 n : ℝ) - 2 * (n : ℝ)) / Real.sqrt (n : ℝ) - 4 := by
      rw [div_sub' hsn_pos.ne', lt_div_iff₀ hsn_pos]
      have hq12 : 12 ≤ 40 * q := by nlinarith
      have hlhs : -(40 / q) * Real.sqrt (n : ℝ) = -40 * q := by
        rw [← hq_sq]; field_simp [hq_pos.ne']
      linarith
    linarith
  · have hstep : ((P2 n : ℝ) - 2 * (n : ℝ)) / Real.sqrt (n : ℝ) - 4 ≤ 40 / q := by
      rw [div_sub' hsn_pos.ne', div_le_iff₀ hsn_pos]
      have hrhs : 40 / q * Real.sqrt (n : ℝ) = 40 * q := by
        rw [← hq_sq]; field_simp [hq_pos.ne']
      linarith
    exact hstep.trans_lt h40

end TwoCnfAmo
