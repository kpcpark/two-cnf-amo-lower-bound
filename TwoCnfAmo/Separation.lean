import TwoCnfAmo.Potential

/-!
# TwoCnfAmo.Separation — Verbatim Input-PC (`arXiv:2603.28954v2` Def. 2) and KSV 2019 3-CNF Separation

Formalizes Main Theorem 2 (unconditional negative resolution of KSV 2019 Question 7.1):
1. Verbatim KPS Definition 2 (SAT 2026 Def. 6) Input Propagation Completeness `IsPropComplete X φ`
   quantified over input literals `lit(X)` (`UPDerive`, `UPUnsat`, `EntailsLit`).
2. `AtMostOne` Input-PC characterization `isPropComplete_of_amo_unit`:
   `IsAmoEnc X φ → (∀ x ≠ y ∈ X, UPDerive φ {(x, true)} (y, false)) → IsPropComplete X φ`.
3. Non-recursive 1-level product `AMOI_1(q, z_r)` (`≤ 2q + 6⌊√q⌋` clauses of width `2`, `∀ q ≥ 1`)
   with full forward and backward unit propagation.
4. Non-recursive Sinz `AtMost_2(p)` (`≤ 5p - 10` clauses of width `≤ 3`, `∀ p ≥ 3`) with full
   3-case unit propagation (`a < b < c`, `a < c < b`, `c < a < b`).
5. Non-recursive Option A 3-CNF `ME_A(n)` (`p = ⌈n^{1/6}⌉ + 2`, `q = ⌊√(n / C(p,2))⌋ + 1`) and
   unconditional strict separation `∀ n ≥ 4_826_810, (meA n).card < P2 n` (zero lookup, zero
   `native_decide`; sharp computational thresholds `417,962` for Lean's `floor-sqrt+1` `AMOI_1`
   and `446,892` for `ceil-sqrt` `AMOI_1` verified in `verify/two_cnf_amo_verify.py`).
-/

namespace TwoCnfAmo

open Finset

/-! ### 1. Verbatim KPS Definition 2 Input Propagation Completeness (`lit(X)`) -/

inductive UPDerive (φ : CNF) (A : Set Lit) : Lit → Prop
  | assump {l : Lit} : l ∈ A → UPDerive φ A l
  | unit {c : Finset Lit} {l : Lit} :
      c ∈ φ → l ∈ c → (∀ u ∈ c, u ≠ l → UPDerive φ A (negLit u)) → UPDerive φ A l

def UPUnsat (φ : CNF) (A : Set Lit) : Prop :=
  (∃ l, UPDerive φ A l ∧ UPDerive φ A (negLit l)) ∨
  (∃ c ∈ φ, ∀ u ∈ c, UPDerive φ A (negLit u))

def EntailsLit (φ : CNF) (A : Finset Lit) (l : Lit) : Prop :=
  ∀ σ : Var → Bool, SatCNF σ φ → (∀ a ∈ A, evalLit σ a = true) → evalLit σ l = true

/-- Verbatim KPS (`arXiv:2603.28954v2` Def. 2 / `LIPIcs.SAT.2026.23` Def. 6) Propagation Completeness
    quantified over input literals `lit(X)`. -/
def IsPropComplete (X : Finset Var) (φ : CNF) : Prop :=
  ∀ (A : Finset Lit) (l : Lit),
    (∀ a ∈ A, a.1 ∈ X) → l.1 ∈ X → EntailsLit φ A l →
    UPDerive φ (A : Set Lit) l ∨ UPUnsat φ (A : Set Lit)

theorem upDerive_mono {φ1 φ2 : CNF} {A1 A2 : Set Lit} (hφ : φ1 ⊆ φ2) (hA : A1 ⊆ A2)
    {l : Lit} (h : UPDerive φ1 A1 l) : UPDerive φ2 A2 l := by
  induction h with
  | assump ha => exact UPDerive.assump (hA ha)
  | unit hc hl _ ih => exact UPDerive.unit (hφ hc) hl ih

theorem upDerive_bin {φ : CNF} {A : Set Lit} {a b : Lit}
    (hc : ({a, b} : Finset Lit) ∈ φ) (ha : UPDerive φ A (negLit a)) : UPDerive φ A b := by
  refine UPDerive.unit hc (by simp) (fun u hu hne => ?_)
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact ha
  · exact absurd (Finset.mem_singleton.mp hu') hne

theorem upDerive_tri {φ : CNF} {A : Set Lit} {a b c : Lit}
    (hc : ({a, b, c} : Finset Lit) ∈ φ)
    (ha : UPDerive φ A (negLit a)) (hb : UPDerive φ A (negLit b)) : UPDerive φ A c := by
  refine UPDerive.unit hc (by simp) (fun u hu hne => ?_)
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact ha
  · rcases Finset.mem_insert.mp hu' with rfl | hu''
    · exact hb
    · exact absurd (Finset.mem_singleton.mp hu'') hne

theorem isPropComplete_of_amo_unit {X : Finset Var} {φ : CNF}
    (hamo : IsAmoEnc X φ)
    (hup : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → UPDerive φ {(x, true)} (y, false)) :
    IsPropComplete X φ := by
  intro A l hAX hlX hEnt
  by_cases hconf : ∃ v, (v, true) ∈ A ∧ (v, false) ∈ A
  · right; left; rcases hconf with ⟨v, ht, hf⟩
    exact ⟨(v, true), UPDerive.assump ht, UPDerive.assump hf⟩
  · push Not at hconf
    by_cases hpos : ∃ x, (x, true) ∈ A
    · rcases hpos with ⟨x, hxA⟩
      have hxX : x ∈ X := hAX (x, true) hxA
      by_cases hpos2 : ∃ y, y ≠ x ∧ (y, true) ∈ A
      · right; left; rcases hpos2 with ⟨y, hyx, hyA⟩
        have hyX : y ∈ X := hAX (y, true) hyA
        have hder : UPDerive φ (A : Set Lit) (y, false) :=
          upDerive_mono subset_rfl (Set.singleton_subset_iff.mpr hxA) (hup x hxX y hyX hyx.symm)
        exact ⟨(y, true), UPDerive.assump hyA, hder⟩
      · push Not at hpos2
        let τx : Var → Bool := fun v => decide (v = x)
        have hτamo : AtMostOne X τx := by
          have hsub : X.filter (fun v => τx v = true) ⊆ {x} := fun v hv => by
            simp [τx] at hv; exact Finset.mem_singleton.mpr hv.2
          exact (Finset.card_le_card hsub).trans (by simp)
        rcases (hamo τx).mp hτamo with ⟨σ, hσEq, hσSat⟩
        have hσA : ∀ a ∈ A, evalLit σ a = true := by
          intro a ha
          have haX : a.1 ∈ X := hAX a ha
          rw [evalLit_eq_true, hσEq a.1 haX]
          rcases a with ⟨va, ba⟩; cases ba
          · simp only [τx, decide_eq_false_iff_not]
            rintro rfl; exact hconf va hxA ha
          · simp only [τx, decide_eq_true_eq]
            by_contra hne; exact hpos2 va hne ha
        have hlT : evalLit σ l = true := hEnt σ hσSat hσA
        rw [evalLit_eq_true, hσEq l.1 hlX] at hlT
        left
        rcases l with ⟨vl, bl⟩
        by_cases hvx : vl = x
        · subst hvx; simp only [τx, decide_true] at hlT; subst hlT
          exact UPDerive.assump hxA
        · simp only [τx, decide_eq_false hvx] at hlT; subst hlT
          exact upDerive_mono subset_rfl (Set.singleton_subset_iff.mpr hxA) (hup x hxX vl hlX (Ne.symm hvx))
    · push Not at hpos
      have hamo0 : AtMostOne X (fun _ => false) := by simp [AtMostOne, AtMostK]
      rcases (hamo (fun _ => false)).mp hamo0 with ⟨σ0, hσ0Eq, hσ0Sat⟩
      have hσ0A : ∀ a ∈ A, evalLit σ0 a = true := by
        intro a ha
        rcases a with ⟨va, ba⟩; cases ba
        · rw [evalLit_eq_true, hσ0Eq va (hAX _ ha)]
        · exact absurd ha (hpos va)
      have hl0 := hEnt σ0 hσ0Sat hσ0A
      rw [evalLit_eq_true, hσ0Eq l.1 hlX] at hl0
      rcases l with ⟨vl, bl⟩; simp only at hl0; subst hl0
      left; apply UPDerive.assump
      by_contra hnotA
      let τv : Var → Bool := fun v => decide (v = vl)
      have hτamo : AtMostOne X τv := by
        have hsub : X.filter (fun v => τv v = true) ⊆ {vl} := fun v hv => by
          simp [τv] at hv; exact Finset.mem_singleton.mpr hv.2
        exact (Finset.card_le_card hsub).trans (by simp)
      rcases (hamo τv).mp hτamo with ⟨σv, hσvEq, hσvSat⟩
      have hσvA : ∀ a ∈ A, evalLit σv a = true := by
        intro a ha
        rcases a with ⟨va, ba⟩; cases ba
        · rw [evalLit_eq_true, hσvEq va (hAX _ ha)]
          simp only [τv, decide_eq_false_iff_not]
          rintro rfl; exact hnotA ha
        · exact absurd ha (hpos va)
      have hbot := hEnt σv hσvSat hσvA
      rw [evalLit_eq_true, hσvEq vl hlX] at hbot; simp [τv] at hbot

/-! ### 2. Non-Recursive Sinz `AMOI`, Sinz `AMO`, 1-Level Product `AMOI_1`, & Sinz `AtMost_2` (as `CNF`) -/

def cl2 (a b : Lit) : Finset Lit := {a, b}
def cl3 (a b c : Lit) : Finset Lit := {a, b, c}

theorem cl2_card (a b : Lit) : (cl2 a b).card ≤ 3 :=
  Finset.card_le_two.trans (by decide)

theorem cl3_card (a b c : Lit) : (cl3 a b c).card ≤ 3 := Finset.card_le_three

theorem satClause_cl2 {σ : Var → Bool} {a b : Lit} :
    SatClause σ (cl2 a b) ↔ evalLit σ a = true ∨ evalLit σ b = true := by
  simp [SatClause, cl2]

theorem satClause_cl3 {σ : Var → Bool} {a b c : Lit} :
    SatClause σ (cl3 a b c) ↔ evalLit σ a = true ∨ evalLit σ b = true ∨ evalLit σ c = true := by
  simp [SatClause, cl3]

/-- Sinz `AMOI(s, z)` on `x 0 .. x (s-1)` with auxiliaries `a 0 .. a (s-2)` and output `a (s-1) = z`.
    Requires `1 ≤ s`; clause count `≤ 3 * s - 2` and max width `≤ 2`. -/
def sinzAmoiCNF (x : ℕ → Var) (a : ℕ → Var) (z : Var) (s : ℕ) : CNF :=
  let ind (k : ℕ) : Var := if k < s - 1 then a k else z
  {cl2 (x 0, false) (ind 0, true)} ∪
  (Finset.Ico 1 s).biUnion (fun i =>
    {cl2 (x i, false) (ind i, true),
     cl2 (ind (i - 1), false) (ind i, true),
     cl2 (x i, false) (ind (i - 1), false)})

theorem sinzAmoiCNF_card_le (x a : ℕ → Var) (z : Var) {s : ℕ} (hs : 1 ≤ s) :
    (sinzAmoiCNF x a z s).card ≤ 3 * s - 2 := by
  dsimp only [sinzAmoiCNF]
  have h1 : ({cl2 (x 0, false) (if 0 < s - 1 then a 0 else z, true)} : CNF).card = 1 :=
    Finset.card_singleton _
  have h2 : ((Finset.Ico 1 s).biUnion (fun i =>
      ({cl2 (x i, false) (if i < s - 1 then a i else z, true),
        cl2 (if i - 1 < s - 1 then a (i - 1) else z, false) (if i < s - 1 then a i else z, true),
        cl2 (x i, false) (if i - 1 < s - 1 then a (i - 1) else z, false)} : CNF))).card ≤
      3 * (s - 1) := by
    calc _ ≤ ∑ _i ∈ Finset.Ico 1 s, 3 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_le_three)
      _ = 3 * (s - 1) := by simp [Nat.card_Ico, mul_comm]
  exact (Finset.card_union_le _ _).trans (by omega)

theorem sinzAmoiCNF_width {x a : ℕ → Var} {z : Var} {s : ℕ} {c : Finset Lit}
    (hc : c ∈ sinzAmoiCNF x a z s) : c.card ≤ 3 := by
  unfold sinzAmoiCNF at hc
  rcases Finset.mem_union.mp hc with h1 | h2
  · rw [Finset.mem_singleton.mp h1]; exact cl2_card _ _
  · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hci⟩
    rcases Finset.mem_insert.mp hci with rfl | hci'
    · exact cl2_card _ _
    · rcases Finset.mem_insert.mp hci' with rfl | hci''
      · exact cl2_card _ _
      · rw [Finset.mem_singleton.mp hci'']; exact cl2_card _ _

theorem sinzAmoiCNF_sat {x a : ℕ → Var} {z : Var} {s : ℕ} (hs : 1 ≤ s) {σ : Var → Bool}
    (hcase : (∀ k < s, σ (x k) = false) ∧ (∀ k < s, σ (a k) = false) ∧ σ z = false ∨
      ∃ r < s, (∀ k < s, σ (x k) = decide (k = r)) ∧ (∀ k < s, σ (a k) = decide (r ≤ k)) ∧ σ z = true) :
    SatCNF σ (sinzAmoiCNF x a z s) := by
  intro c hc; unfold sinzAmoiCNF at hc
  let ind (k : ℕ) : Var := if k < s - 1 then a k else z
  have hind : ∀ k < s, (∀ k' < s, σ (a k') = false) ∧ σ z = false → σ (ind k) = false := by
    intro k hk ⟨ha, hz⟩; dsimp only [ind]; split_ifs; exact ha k hk; exact hz
  have hindR : ∀ r < s, ∀ k < s, (∀ k' < s, σ (a k') = decide (r ≤ k')) ∧ σ z = true →
      σ (ind k) = decide (r ≤ k) := by
    intro r hr k hk ⟨ha, hz⟩; dsimp only [ind]; split_ifs with hlt
    · exact ha k hk
    · have hle : r ≤ k := by omega
      rw [hz]; simp [hle]
  rcases hcase with ⟨hx0, ha0, hz0⟩ | ⟨r, hr, hxr, har, hzr⟩
  · rcases Finset.mem_union.mp hc with h1 | h2
    · rw [Finset.mem_singleton.mp h1, satClause_cl2]; left; simp [hx0 0 (by omega)]
    · rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hci⟩
      have his : i < s := (Finset.mem_Ico.mp hi).2
      rcases Finset.mem_insert.mp hci with rfl | hci'
      · rw [satClause_cl2]; left; simp [hx0 i his]
      · rcases Finset.mem_insert.mp hci' with rfl | hci''
        · rw [satClause_cl2]; left
          have := hind (i - 1) (by omega) ⟨ha0, hz0⟩
          simp [ind] at this; simp [this]
        · rw [Finset.mem_singleton.mp hci'', satClause_cl2]; left; simp [hx0 i his]
  · rcases Finset.mem_union.mp hc with h1 | h2
    · rw [Finset.mem_singleton.mp h1, satClause_cl2]
      have h0 := hindR r hr 0 (by omega) ⟨har, hzr⟩
      simp only [evalLit_neg_var, evalLit_pos, hxr 0 (by omega)]; dsimp only [ind] at h0; rw [h0]
      by_cases h0r : 0 = r <;> simp [h0r]
    · rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hci⟩
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have his : i < s := (Finset.mem_Ico.mp hi).2
      have h_i := hindR r hr i his ⟨har, hzr⟩
      have h_im1 := hindR r hr (i - 1) (by omega) ⟨har, hzr⟩
      dsimp only [ind] at h_i h_im1
      rcases Finset.mem_insert.mp hci with rfl | hci'
      · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, hxr i his, h_i]
        by_cases hir : i = r <;> simp [hir]
      · rcases Finset.mem_insert.mp hci' with rfl | hci''
        · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, h_i, h_im1]
          by_cases hle : r ≤ i - 1
          · right; simp; omega
          · left; simp [hle]
        · rw [Finset.mem_singleton.mp hci'', satClause_cl2]; simp only [evalLit_neg_var, hxr i his, h_im1]
          by_cases hir : i = r
          · right; simp; omega
          · left; simp [hir]

theorem sinzAmoiCNF_up {φ : CNF} {A : Set Lit} {x a : ℕ → Var} {z : Var} {s : ℕ}
    (hs : 1 ≤ s) (hsub : sinzAmoiCNF x a z s ⊆ φ) :
    (∀ i < s, UPDerive φ A (x i, true) →
      UPDerive φ A (z, true) ∧ ∀ j < s, j ≠ i → UPDerive φ A (x j, false)) ∧
    (UPDerive φ A (z, false) → ∀ j < s, UPDerive φ A (x j, false)) := by
  let ind (k : ℕ) : Var := if k < s - 1 then a k else z
  have hind_last : ind (s - 1) = z := by dsimp only [ind]; split_ifs with h; omega; rfl
  have hmem0 : cl2 (x 0, false) (ind 0, true) ∈ φ := hsub (by unfold sinzAmoiCNF; simp [ind])
  have hmemI : ∀ i, 1 ≤ i → i < s →
      cl2 (x i, false) (ind i, true) ∈ φ ∧
      cl2 (ind (i - 1), false) (ind i, true) ∈ φ ∧
      cl2 (x i, false) (ind (i - 1), false) ∈ φ := fun i hi1 his => by
    have hi : i ∈ Finset.Ico 1 s := Finset.mem_Ico.mpr ⟨hi1, his⟩
    exact ⟨hsub (by unfold sinzAmoiCNF; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, by simp [ind]⟩)),
      hsub (by unfold sinzAmoiCNF; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, by simp [ind]⟩)),
      hsub (by unfold sinzAmoiCNF; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, by simp [ind]⟩))⟩
  have hfwd : ∀ i < s, UPDerive φ A (x i, true) → ∀ k, i ≤ k → k < s → UPDerive φ A (ind k, true) := by
    intro i his hxi k hik hks
    induction k with
    | zero =>
      have hi0 : i = 0 := by omega
      exact upDerive_bin hmem0 (by simpa [hi0] using hxi)
    | succ k ih =>
      by_cases hki : i = k + 1
      · exact upDerive_bin (hmemI (k + 1) (by omega) hks).1 (by simpa [hki] using hxi)
      · exact upDerive_bin (hmemI (k + 1) (by omega) hks).2.1 (by simpa using ih (by omega) (by omega))
  have hbwd : ∀ k < s, UPDerive φ A (ind k, false) → ∀ t ≤ k, UPDerive φ A (ind t, false) := by
    intro k hks hkF t htk
    have hdiff : ∀ d, t + d = k → UPDerive φ A (ind t, false) := by
      intro d; induction d generalizing t with
      | zero => intro heq; have ht : t = k := (by omega); rw [ht]; exact hkF
      | succ d ih =>
        intro heq
        have hnext : UPDerive φ A (ind (t + 1), false) := ih (t + 1) (by omega) (by omega)
        have hc := (hmemI (t + 1) (by omega) (by omega)).2.1
        have hswap : cl2 (ind (t + 1), true) (ind t, false) ∈ φ := by
          simpa [cl2, Finset.pair_comm] using hc
        exact upDerive_bin hswap (by simpa using hnext)
    exact hdiff (k - t) (by omega)
  have hindF_x : ∀ t < s, UPDerive φ A (ind t, false) → UPDerive φ A (x t, false) := by
    intro t hts htF
    rcases t with _ | t
    · have hswap : cl2 (ind 0, true) (x 0, false) ∈ φ := by simpa [cl2, Finset.pair_comm] using hmem0
      exact upDerive_bin hswap (by simpa using htF)
    · have hswap : cl2 (ind (t + 1), true) (x (t + 1), false) ∈ φ := by
        simpa [cl2, Finset.pair_comm] using (hmemI (t + 1) (by omega) hts).1
      exact upDerive_bin hswap (by simpa using htF)
  refine ⟨fun i his hxi => ⟨hind_last ▸ hfwd i his hxi (s - 1) (by omega) (by omega), fun j hjs hji => ?_⟩,
    fun hzF j hjs => hindF_x j hjs (hbwd (s - 1) (by omega) (hind_last.symm ▸ hzF) j (by omega))⟩
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · have haim1 : UPDerive φ A (ind (i - 1), false) := by
      have hc := (hmemI i (by omega) his).2.2
      exact upDerive_bin hc (by simpa using hxi)
    exact hindF_x j hjs (hbwd (i - 1) (by omega) haim1 j (by omega))
  · have hajm1 : UPDerive φ A (ind (j - 1), true) := hfwd i his hxi (j - 1) (by omega) (by omega)
    have hswap : cl2 (ind (j - 1), false) (x j, false) ∈ φ := by
      simpa [cl2, Finset.pair_comm] using (hmemI j (by omega) hjs).2.2
    exact upDerive_bin hswap (by simpa using hajm1)

/-- Sinz `AMO(s)` on `x 0 .. x (s-1)` with auxiliaries `b 0 .. b (s-2)` (`s ≥ 2`, `≤ 3 * s - 4` clauses). -/
def sinzAmoCNF (x b : ℕ → Var) (s : ℕ) : CNF :=
  {cl2 (x 0, false) (b 0, true), cl2 (x (s - 1), false) (b (s - 2), false)} ∪
  (Finset.Ico 1 (s - 1)).biUnion (fun i =>
    {cl2 (x i, false) (b i, true),
     cl2 (b (i - 1), false) (b i, true),
     cl2 (x i, false) (b (i - 1), false)})

theorem sinzAmoCNF_card_le (x b : ℕ → Var) {s : ℕ} (hs : 2 ≤ s) :
    (sinzAmoCNF x b s).card ≤ 3 * s - 4 := by
  unfold sinzAmoCNF
  have h1 : ({cl2 (x 0, false) (b 0, true), cl2 (x (s - 1), false) (b (s - 2), false)} : CNF).card ≤ 2 :=
    Finset.card_le_two
  have h2 : ((Finset.Ico 1 (s - 1)).biUnion (fun i =>
      ({cl2 (x i, false) (b i, true), cl2 (b (i - 1), false) (b i, true),
        cl2 (x i, false) (b (i - 1), false)} : CNF))).card ≤ 3 * (s - 2) := by
    calc _ ≤ ∑ _i ∈ Finset.Ico 1 (s - 1), 3 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_le_three)
      _ = 3 * (s - 2) := by simp [Nat.card_Ico]; omega
  exact (Finset.card_union_le _ _).trans (by omega)

theorem sinzAmoCNF_width {x b : ℕ → Var} {s : ℕ} {c : Finset Lit}
    (hc : c ∈ sinzAmoCNF x b s) : c.card ≤ 3 := by
  unfold sinzAmoCNF at hc
  rcases Finset.mem_union.mp hc with h1 | h2
  · rcases Finset.mem_insert.mp h1 with rfl | h1'
    · exact cl2_card _ _
    · rw [Finset.mem_singleton.mp h1']; exact cl2_card _ _
  · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hci⟩
    rcases Finset.mem_insert.mp hci with rfl | hci'
    · exact cl2_card _ _
    · rcases Finset.mem_insert.mp hci' with rfl | hci''
      · exact cl2_card _ _
      · rw [Finset.mem_singleton.mp hci'']; exact cl2_card _ _

theorem sinzAmoCNF_sat {x b : ℕ → Var} {s : ℕ} (hs : 2 ≤ s) {σ : Var → Bool}
    (hcase : (∀ k < s, σ (x k) = false) ∧ (∀ k < s, σ (b k) = false) ∨
      ∃ r < s, (∀ k < s, σ (x k) = decide (k = r)) ∧ (∀ k < s, σ (b k) = decide (r ≤ k))) :
    SatCNF σ (sinzAmoCNF x b s) := by
  intro c hc; unfold sinzAmoCNF at hc
  rcases hcase with ⟨hx0, hb0⟩ | ⟨r, hr, hxr, hbr⟩
  · rcases Finset.mem_union.mp hc with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · rw [satClause_cl2]; left; simp [hx0 0 (by omega)]
      · rw [Finset.mem_singleton.mp h1', satClause_cl2]; left; simp [hx0 (s - 1) (by omega)]
    · rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hci⟩
      have his : i < s - 1 := (Finset.mem_Ico.mp hi).2
      rcases Finset.mem_insert.mp hci with rfl | hci'
      · rw [satClause_cl2]; left; simp [hx0 i (by omega)]
      · rcases Finset.mem_insert.mp hci' with rfl | hci''
        · rw [satClause_cl2]; left; simp [hb0 (i - 1) (by omega)]
        · rw [Finset.mem_singleton.mp hci'', satClause_cl2]; left; simp [hx0 i (by omega)]
  · rcases Finset.mem_union.mp hc with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, hxr 0 (by omega), hbr 0 (by omega)]
        by_cases h0 : 0 = r <;> simp [h0]
      · rw [Finset.mem_singleton.mp h1', satClause_cl2]
        simp only [evalLit_neg_var, hxr (s - 1) (by omega), hbr (s - 2) (by omega)]
        by_cases hl : s - 1 = r
        · right; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
        · left; simp [hl]
    · rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hci⟩
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have his : i < s - 1 := (Finset.mem_Ico.mp hi).2
      rcases Finset.mem_insert.mp hci with rfl | hci'
      · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, hxr i (by omega), hbr i (by omega)]
        by_cases hir : i = r <;> simp [hir]
      · rcases Finset.mem_insert.mp hci' with rfl | hci''
        · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, hbr i (by omega), hbr (i - 1) (by omega)]
          by_cases hle : r ≤ i - 1
          · right; simp; omega
          · left; simp [hle]
        · rw [Finset.mem_singleton.mp hci'', satClause_cl2]
          simp only [evalLit_neg_var, hxr i (by omega), hbr (i - 1) (by omega)]
          by_cases hir : i = r
          · right; simp; omega
          · left; simp [hir]

theorem sinzAmoCNF_up {φ : CNF} {A : Set Lit} {x b : ℕ → Var} {s : ℕ}
    (hs : 2 ≤ s) (hsub : sinzAmoCNF x b s ⊆ φ)
    {i j : ℕ} (hi : i < s) (hj : j < s) (hij : i ≠ j)
    (hxi : UPDerive φ A (x i, true)) : UPDerive φ A (x j, false) := by
  have hmem0 : cl2 (x 0, false) (b 0, true) ∈ φ := hsub (by unfold sinzAmoCNF; simp)
  have hmemE : cl2 (x (s - 1), false) (b (s - 2), false) ∈ φ := hsub (by unfold sinzAmoCNF; simp)
  have hmemI : ∀ k, 1 ≤ k → k < s - 1 →
      cl2 (x k, false) (b k, true) ∈ φ ∧
      cl2 (b (k - 1), false) (b k, true) ∈ φ ∧
      cl2 (x k, false) (b (k - 1), false) ∈ φ := fun k hk1 hks => by
    have hk : k ∈ Finset.Ico 1 (s - 1) := Finset.mem_Ico.mpr ⟨hk1, hks⟩
    exact ⟨hsub (by unfold sinzAmoCNF; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩)),
      hsub (by unfold sinzAmoCNF; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩)),
      hsub (by unfold sinzAmoCNF; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩))⟩
  have hfwd : ∀ k, i ≤ k → k < s - 1 → UPDerive φ A (b k, true) := by
    intro k hik hks
    induction k with
    | zero =>
      have hi0 : i = 0 := by omega
      rw [hi0] at hxi; exact upDerive_bin hmem0 hxi
    | succ k ih =>
      by_cases hki : i = k + 1
      · exact upDerive_bin (hmemI (k + 1) (by omega) hks).1 (by simpa [hki] using hxi)
      · exact upDerive_bin (hmemI (k + 1) (by omega) hks).2.1 (by simpa using ih (by omega) (by omega))
  have hbwd : ∀ k < s - 1, UPDerive φ A (b k, false) → ∀ t ≤ k, UPDerive φ A (b t, false) := by
    intro k hks hkF t htk
    have hdiff : ∀ d, t + d = k → UPDerive φ A (b t, false) := by
      intro d; induction d generalizing t with
      | zero => intro heq; have ht : t = k := (by omega); rw [ht]; exact hkF
      | succ d ih =>
        intro heq
        have hnext := ih (t + 1) (by omega) (by omega)
        have hswap : cl2 (b (t + 1), true) (b t, false) ∈ φ := by
          simpa [cl2, Finset.pair_comm] using (hmemI (t + 1) (by omega) (by omega)).2.1
        exact upDerive_bin hswap (by simpa using hnext)
    exact hdiff (k - t) (by omega)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hbm : UPDerive φ A (b (j - 1), true) := hfwd (j - 1) (by omega) (by omega)
    by_cases hje : j = s - 1
    · have hswap : cl2 (b (s - 2), false) (x (s - 1), false) ∈ φ := by
        simpa [cl2, Finset.pair_comm] using hmemE
      have hjm : j - 1 = s - 2 := by omega
      rw [hje]; exact upDerive_bin hswap (by rw [← hjm]; simpa using hbm)
    · have hswap : cl2 (b (j - 1), false) (x j, false) ∈ φ := by
        simpa [cl2, Finset.pair_comm] using (hmemI j (by omega) (by omega)).2.2
      exact upDerive_bin hswap (by simpa using hbm)
  · have hbim1 : UPDerive φ A (b (i - 1), false) := by
      by_cases hie : i = s - 1
      · have him : i - 1 = s - 2 := by omega
        rw [him]; exact upDerive_bin hmemE (by rw [← hie]; simpa using hxi)
      · exact upDerive_bin (hmemI i (by omega) (by omega)).2.2 (by simpa using hxi)
    have hbj : UPDerive φ A (b j, false) := hbwd (i - 1) (by omega) hbim1 j (by omega)
    rcases j with _ | j
    · have hswap : cl2 (b 0, true) (x 0, false) ∈ φ := by simpa [cl2, Finset.pair_comm] using hmem0
      exact upDerive_bin hswap (by simpa using hbj)
    · have hswap : cl2 (b (j + 1), true) (x (j + 1), false) ∈ φ := by
        simpa [cl2, Finset.pair_comm] using (hmemI (j + 1) (by omega) (by omega)).1
      exact upDerive_bin hswap (by simpa using hbj)

/-- Non-recursive Sinz `AtMost_2(p)` on `z 0 .. z (p-1)` using auxiliaries `s1 0 .. s1 (p-2)` and
    `s2 0 .. s2 (p-3)` (`p ≥ 3`, `≤ 5 * p - 10` clauses of width `≤ 3`). -/
def sinzAtMost2CNF (z s1 s2 : ℕ → Var) (p : ℕ) : CNF :=
  {cl2 (z 0, false) (s1 0, true), cl2 (z (p - 1), false) (s2 (p - 3), false)} ∪
  (Finset.Ico 1 (p - 1)).biUnion (fun i =>
    {cl2 (z i, false) (s1 i, true),
     cl2 (s1 (i - 1), false) (s1 i, true),
     cl3 (z i, false) (s1 (i - 1), false) (s2 (i - 1), true)}) ∪
  (Finset.Ico 2 (p - 1)).biUnion (fun i =>
    {cl2 (s2 (i - 2), false) (s2 (i - 1), true),
     cl2 (z i, false) (s2 (i - 2), false)})

theorem sinzAtMost2CNF_card_le (z s1 s2 : ℕ → Var) {p : ℕ} (hp : 3 ≤ p) :
    (sinzAtMost2CNF z s1 s2 p).card ≤ 5 * p - 10 := by
  unfold sinzAtMost2CNF
  have h1 : ({cl2 (z 0, false) (s1 0, true), cl2 (z (p - 1), false) (s2 (p - 3), false)} : CNF).card ≤ 2 :=
    Finset.card_le_two
  have h2 : ((Finset.Ico 1 (p - 1)).biUnion (fun i =>
      ({cl2 (z i, false) (s1 i, true), cl2 (s1 (i - 1), false) (s1 i, true),
        cl3 (z i, false) (s1 (i - 1), false) (s2 (i - 1), true)} : CNF))).card ≤ 3 * (p - 2) := by
    calc _ ≤ ∑ _i ∈ Finset.Ico 1 (p - 1), 3 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_le_three)
      _ = 3 * (p - 2) := by simp [Nat.card_Ico]; omega
  have h3 : ((Finset.Ico 2 (p - 1)).biUnion (fun i =>
      ({cl2 (s2 (i - 2), false) (s2 (i - 1), true),
        cl2 (z i, false) (s2 (i - 2), false)} : CNF))).card ≤ 2 * (p - 3) := by
    calc _ ≤ ∑ _i ∈ Finset.Ico 2 (p - 1), 2 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_le_two)
      _ = 2 * (p - 3) := by simp [Nat.card_Ico]; omega
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega))

theorem sinzAtMost2CNF_width {z s1 s2 : ℕ → Var} {p : ℕ} {c : Finset Lit}
    (hc : c ∈ sinzAtMost2CNF z s1 s2 p) : c.card ≤ 3 := by
  unfold sinzAtMost2CNF at hc
  rcases Finset.mem_union.mp hc with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · exact cl2_card _ _
      · rw [Finset.mem_singleton.mp h1']; exact cl2_card _ _
    · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hci⟩
      rcases Finset.mem_insert.mp hci with rfl | hci'
      · exact cl2_card _ _
      · rcases Finset.mem_insert.mp hci' with rfl | hci''
        · exact cl2_card _ _
        · rw [Finset.mem_singleton.mp hci'']; exact cl3_card _ _ _
  · rcases Finset.mem_biUnion.mp h3 with ⟨_, _, hci⟩
    rcases Finset.mem_insert.mp hci with rfl | hci'
    · exact cl2_card _ _
    · rw [Finset.mem_singleton.mp hci']; exact cl2_card _ _

theorem sinzAtMost2CNF_sat {z s1 s2 : ℕ → Var} {p : ℕ} (hp : 3 ≤ p) {σ : Var → Bool}
    (hcase : (∀ k, σ (z k) = false) ∧ (∀ k, σ (s1 k) = false) ∧ (∀ k, σ (s2 k) = false) ∨
      ∃ a b, a < b ∧ b < p ∧
        (∀ k, σ (z k) = decide (k = a ∨ k = b)) ∧
        (∀ k, σ (s1 k) = decide (a ≤ k)) ∧
        (∀ k, σ (s2 k) = decide (b - 1 ≤ k))) :
    SatCNF σ (sinzAtMost2CNF z s1 s2 p) := by
  intro c hc; unfold sinzAtMost2CNF at hc
  rcases hcase with ⟨hz0, hs10, hs20⟩ | ⟨a, b, hab, hbp, hzab, hs1ab, hs2ab⟩
  · rcases Finset.mem_union.mp hc with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · rw [satClause_cl2]; left; simp [hz0]
        · rw [Finset.mem_singleton.mp h1', satClause_cl2]; left; simp [hz0]
      · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hci⟩
        rcases Finset.mem_insert.mp hci with rfl | hci'
        · rw [satClause_cl2]; left; simp [hz0]
        · rcases Finset.mem_insert.mp hci' with rfl | hci''
          · rw [satClause_cl2]; left; simp [hs10]
          · rw [Finset.mem_singleton.mp hci'', satClause_cl3]; left; simp [hz0]
    · rcases Finset.mem_biUnion.mp h3 with ⟨_, _, hci⟩
      rcases Finset.mem_insert.mp hci with rfl | hci'
      · rw [satClause_cl2]; left; simp [hs20]
      · rw [Finset.mem_singleton.mp hci', satClause_cl2]; left; simp [hz0]
  · rcases Finset.mem_union.mp hc with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, hzab, hs1ab]
          by_cases h0 : 0 = a ∨ 0 = b
          · right; simp; omega
          · left; simp [h0]
        · rw [Finset.mem_singleton.mp h1', satClause_cl2]; simp only [evalLit_neg_var, hzab, hs2ab]
          by_cases hl : p - 1 = a ∨ p - 1 = b
          · right; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
          · left; simp [hl]
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hci⟩
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        rcases Finset.mem_insert.mp hci with rfl | hci'
        · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, hzab, hs1ab]
          by_cases hia : i = a ∨ i = b
          · right; simp; omega
          · left; simp [hia]
        · rcases Finset.mem_insert.mp hci' with rfl | hci''
          · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, hs1ab]
            by_cases hle : a ≤ i - 1
            · right; simp; omega
            · left; simp [hle]
          · rw [Finset.mem_singleton.mp hci'', satClause_cl3]; simp only [evalLit_neg_var, evalLit_pos, hzab, hs1ab, hs2ab]
            by_cases hia : i = a ∨ i = b
            · by_cases hle : a ≤ i - 1
              · right; right; simp; omega
              · right; left; simp [hle]
            · left; simp [hia]
    · rcases Finset.mem_biUnion.mp h3 with ⟨i, hi, hci⟩
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      rcases Finset.mem_insert.mp hci with rfl | hci'
      · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, hs2ab]
        by_cases hle : b - 1 ≤ i - 2
        · right; simp; omega
        · left; simp [hle]
      · rw [Finset.mem_singleton.mp hci', satClause_cl2]; simp only [evalLit_neg_var, hzab, hs2ab]
        by_cases hia : i = a ∨ i = b
        · right; simp; omega
        · left; simp [hia]

theorem sinzAtMost2CNF_up {φ : CNF} {A : Set Lit} {z s1 s2 : ℕ → Var} {p : ℕ}
    (hp : 3 ≤ p) (hsub : sinzAtMost2CNF z s1 s2 p ⊆ φ)
    {a b c : ℕ} (hab : a < b) (hbp : b < p) (hcp : c < p) (hca : c ≠ a) (hcb : c ≠ b)
    (hza : UPDerive φ A (z a, true)) (hzb : UPDerive φ A (z b, true)) :
    UPDerive φ A (z c, false) := by
  have hmem0 : cl2 (z 0, false) (s1 0, true) ∈ φ :=
    hsub (by unfold sinzAtMost2CNF; exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))
  have hmemE : cl2 (z (p - 1), false) (s2 (p - 3), false) ∈ φ :=
    hsub (by unfold sinzAtMost2CNF; exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))
  have hmem1 : ∀ i, 1 ≤ i → i < p - 1 →
      cl2 (z i, false) (s1 i, true) ∈ φ ∧
      cl2 (s1 (i - 1), false) (s1 i, true) ∈ φ ∧
      cl3 (z i, false) (s1 (i - 1), false) (s2 (i - 1), true) ∈ φ := fun i hi1 hip => by
    have hi : i ∈ Finset.Ico 1 (p - 1) := Finset.mem_Ico.mpr ⟨hi1, hip⟩
    exact ⟨hsub (by unfold sinzAtMost2CNF; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩))),
      hsub (by unfold sinzAtMost2CNF; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩))),
      hsub (by unfold sinzAtMost2CNF; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩)))⟩
  have hmem2 : ∀ i, 2 ≤ i → i < p - 1 →
      cl2 (s2 (i - 2), false) (s2 (i - 1), true) ∈ φ ∧
      cl2 (z i, false) (s2 (i - 2), false) ∈ φ := fun i hi2 hip => by
    have hi : i ∈ Finset.Ico 2 (p - 1) := Finset.mem_Ico.mpr ⟨hi2, hip⟩
    exact ⟨hsub (by unfold sinzAtMost2CNF; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩)),
      hsub (by unfold sinzAtMost2CNF; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩))⟩
  have hs1_fwd : ∀ k, a ≤ k → k < p - 1 → UPDerive φ A (s1 k, true) := by
    intro k hak hkp
    induction k with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0] at hza; exact upDerive_bin hmem0 hza
    | succ k ih =>
      by_cases hka : a = k + 1
      · exact upDerive_bin (hmem1 (k + 1) (by omega) hkp).1 (by simpa [hka] using hza)
      · exact upDerive_bin (hmem1 (k + 1) (by omega) hkp).2.1 (by simpa using ih (by omega) (by omega))
  have hs1_bwd : ∀ k < p - 1, UPDerive φ A (s1 k, false) → ∀ t ≤ k, UPDerive φ A (s1 t, false) := by
    intro k hkp hkF t htk
    have hdiff : ∀ d, t + d = k → UPDerive φ A (s1 t, false) := by
      intro d; induction d generalizing t with
      | zero => intro heq; have ht : t = k := (by omega); rw [ht]; exact hkF
      | succ d ih =>
        intro heq
        have hnext := ih (t + 1) (by omega) (by omega)
        have hswap : cl2 (s1 (t + 1), true) (s1 t, false) ∈ φ := by
          simpa [cl2, Finset.pair_comm] using (hmem1 (t + 1) (by omega) (by omega)).2.1
        exact upDerive_bin hswap (by simpa using hnext)
    exact hdiff (k - t) (by omega)
  have hs2_fwd : ∀ r, r < p - 2 → UPDerive φ A (s2 r, true) → ∀ k, r ≤ k → k < p - 2 → UPDerive φ A (s2 k, true) := by
    intro r hrp hrT k hrk hkp
    induction k with
    | zero => have hr0 : r = 0 := (by omega); rw [hr0] at hrT; exact hrT
    | succ k ih =>
      by_cases hkr : r = k + 1
      · simpa [hkr] using hrT
      · have hprev := ih (by omega) (by omega)
        have hc := (hmem2 (k + 2) (by omega) (by omega)).1
        have hcl : cl2 (s2 k, false) (s2 (k + 1), true) ∈ φ := by simpa using hc
        exact upDerive_bin hcl (by simpa using hprev)
  have hs2_bwd : ∀ k < p - 2, UPDerive φ A (s2 k, false) → ∀ t ≤ k, UPDerive φ A (s2 t, false) := by
    intro k hkp hkF t htk
    have hdiff : ∀ d, t + d = k → UPDerive φ A (s2 t, false) := by
      intro d; induction d generalizing t with
      | zero => intro heq; have ht : t = k := (by omega); rw [ht]; exact hkF
      | succ d ih =>
        intro heq
        have hnext := ih (t + 1) (by omega) (by omega)
        have hswap : cl2 (s2 (t + 1), true) (s2 t, false) ∈ φ := by
          simpa [cl2, Finset.pair_comm] using (hmem2 (t + 2) (by omega) (by omega)).1
        exact upDerive_bin hswap (by simpa using hnext)
    exact hdiff (k - t) (by omega)
  have hb_s2F : 2 ≤ b → UPDerive φ A (s2 (b - 2), false) := fun hb2 => by
    by_cases hbe : b = p - 1
    · have hbm : b - 2 = p - 3 := by omega
      rw [hbm]; exact upDerive_bin hmemE (by rw [← hbe]; simpa using hzb)
    · exact upDerive_bin (hmem2 b hb2 (by omega)).2 (by simpa using hzb)
  by_cases hbc : b < c
  · -- Case 1: a < b < c
    have hs1bm1 : UPDerive φ A (s1 (b - 1), true) := hs1_fwd (b - 1) (by omega) (by omega)
    have hs2bm1 : UPDerive φ A (s2 (b - 1), true) :=
      upDerive_tri (hmem1 b (by omega) (by omega)).2.2 (by simpa using hzb) (by simpa using hs1bm1)
    have hs2cm2 : UPDerive φ A (s2 (c - 2), true) := hs2_fwd (b - 1) (by omega) hs2bm1 (c - 2) (by omega) (by omega)
    by_cases hce : c = p - 1
    · have hcm : c - 2 = p - 3 := by omega
      have hswap : cl2 (s2 (p - 3), false) (z (p - 1), false) ∈ φ := by simpa [cl2, Finset.pair_comm] using hmemE
      rw [hce]; exact upDerive_bin hswap (by rw [← hcm]; simpa using hs2cm2)
    · have hswap : cl2 (s2 (c - 2), false) (z c, false) ∈ φ := by
        simpa [cl2, Finset.pair_comm] using (hmem2 c (by omega) (by omega)).2
      exact upDerive_bin hswap (by simpa using hs2cm2)
  · by_cases hac : a < c
    · -- Case 2: a < c < b
      have hs1cm1 : UPDerive φ A (s1 (c - 1), true) := hs1_fwd (c - 1) (by omega) (by omega)
      have hs2cm1 : UPDerive φ A (s2 (c - 1), false) := hs2_bwd (b - 2) (by omega) (hb_s2F (by omega)) (c - 1) (by omega)
      have hperm : cl3 (s1 (c - 1), false) (s2 (c - 1), true) (z c, false) ∈ φ := by
        have h := (hmem1 c (by omega) (by omega)).2.2
        have heq : cl3 (z c, false) (s1 (c - 1), false) (s2 (c - 1), true) =
            cl3 (s1 (c - 1), false) (s2 (c - 1), true) (z c, false) := by
          ext u; simp only [cl3, mem_insert, mem_singleton]; tauto
        exact heq ▸ h
      exact upDerive_tri hperm (by simpa using hs1cm1) (by simpa using hs2cm1)
    · -- Case 3: c < a < b
      have hs2am1 : UPDerive φ A (s2 (a - 1), false) := hs2_bwd (b - 2) (by omega) (hb_s2F (by omega)) (a - 1) (by omega)
      have hperm : cl3 (z a, false) (s2 (a - 1), true) (s1 (a - 1), false) ∈ φ := by
        have h := (hmem1 a (by omega) (by omega)).2.2
        have heq : cl3 (z a, false) (s1 (a - 1), false) (s2 (a - 1), true) =
            cl3 (z a, false) (s2 (a - 1), true) (s1 (a - 1), false) := by
          ext u; simp only [cl3, mem_insert, mem_singleton]; tauto
        exact heq ▸ h
      have hs1am1 : UPDerive φ A (s1 (a - 1), false) :=
        upDerive_tri hperm (by simpa using hza) (by simpa using hs2am1)
      have hs1c : UPDerive φ A (s1 c, false) := hs1_bwd (a - 1) (by omega) hs1am1 c (by omega)
      rcases c with _ | c
      · have hswap : cl2 (s1 0, true) (z 0, false) ∈ φ := by simpa [cl2, Finset.pair_comm] using hmem0
        exact upDerive_bin hswap (by simpa using hs1c)
      · have hswap : cl2 (s1 (c + 1), true) (z (c + 1), false) ∈ φ := by
          simpa [cl2, Finset.pair_comm] using (hmem1 (c + 1) (by omega) (by omega)).1
        exact upDerive_bin hswap (by simpa using hs1c)

/-! ### 3. Non-Recursive Option A 3-CNF `ME_A(n)` & Main Theorem 2 (`KSV 2019` Strict Separation) -/

theorem upDerive_sound {φ : CNF} {A : Set Lit} {l : Lit} (hder : UPDerive φ A l)
    {σ : Var → Bool} (hφ : SatCNF σ φ) (hA : ∀ a ∈ A, evalLit σ a = true) :
    evalLit σ l = true := by
  induction hder with
  | assump ha => exact hA _ ha
  | @unit c l' hc _ _ ih =>
    rcases hφ c hc with ⟨u, hu, huT⟩
    by_cases hul : u = l'
    · exact hul ▸ huT
    · have hnu := ih u hu hul
      rw [evalLit_neg, huT] at hnu; simp at hnu

private theorem exists_pow6_ge (n : ℕ) : ∃ k : ℕ, n ≤ k ^ 6 :=
  ⟨n, by rcases n with _ | m; simp; exact (pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩

def ceilRoot6 (n : ℕ) : ℕ := Nat.find (exists_pow6_ge n)

theorem le_ceilRoot6_pow (n : ℕ) : n ≤ (ceilRoot6 n) ^ 6 :=
  Nat.find_spec (exists_pow6_ge n)

theorem ceilRoot6_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ceilRoot6 n := by
  by_contra h0
  have hz : ceilRoot6 n = 0 := by omega
  have hle := le_ceilRoot6_pow n; rw [hz] at hle; simp at hle; omega

theorem ceilRoot6_pred_pow_lt {n : ℕ} (hn : 1 ≤ n) : (ceilRoot6 n - 1) ^ 6 < n := by
  have hp := ceilRoot6_pos hn
  have hmin := Nat.find_min (show ∃ k : ℕ, n ≤ k ^ 6 from ⟨n, by
    calc n = n ^ 1 := (pow_one _).symm
      _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by omega)⟩) (show ceilRoot6 n - 1 < ceilRoot6 n by omega)
  omega

theorem ceilRoot6_ge_of_gt {m n : ℕ} (h : m ^ 6 < n) : m + 1 ≤ ceilRoot6 n := by
  by_contra hlt
  have hle : ceilRoot6 n ≤ m := by omega
  have h1 := le_ceilRoot6_pow n
  have h2 : (ceilRoot6 n) ^ 6 ≤ m ^ 6 := Nat.pow_le_pow_left hle 6
  omega

def meP (n : ℕ) : ℕ := ceilRoot6 n + 2
def mePairs (p : ℕ) : ℕ := p * (p - 1) / 2
def meQ (n : ℕ) : ℕ := Nat.sqrt (n / mePairs (meP n)) + 1
def meStride (n : ℕ) : ℕ := meQ n + meP n + 4

theorem two_mul_mePairs (p : ℕ) : 2 * mePairs p = p * (p - 1) := by
  unfold mePairs
  have heven : 2 ∣ p * (p - 1) := by
    rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩
  exact Nat.mul_div_cancel' heven

theorem mePairs_pos {p : ℕ} (hp : 3 ≤ p) : 3 ≤ mePairs p := by
  have h := two_mul_mePairs p
  have h6 : 6 ≤ p * (p - 1) := Nat.mul_le_mul hp (by omega : 2 ≤ p - 1)
  omega

theorem me_capacity {n : ℕ} (hn : 1 ≤ n) : n < mePairs (meP n) * (meQ n * meQ n) := by
  have hp : 3 ≤ meP n := by unfold meP; have := ceilRoot6_pos hn; omega
  have hme : 0 < mePairs (meP n) := by have := mePairs_pos hp; omega
  have hsq : n / mePairs (meP n) < meQ n * meQ n := Nat.lt_succ_sqrt _
  have hdiv := Nat.div_add_mod n (mePairs (meP n))
  have hmod := Nat.mod_lt n hme
  nlinarith

def pairSet (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range p ×ˢ Finset.range p).filter (fun ab => ab.1 < ab.2)

theorem pairSet_card (p : ℕ) : (pairSet p).card = mePairs p := by
  induction p with
  | zero => simp [pairSet, mePairs]
  | succ p ih =>
    have hsplit : pairSet (p + 1) = pairSet p ∪ (Finset.range p).image (fun a => (a, p)) := by
      ext ⟨a, b⟩
      simp only [pairSet, mem_union, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hbp : b = p
        · right; exact ⟨a, by omega, rfl, hbp.symm⟩
        · left; exact ⟨⟨by omega, by omega⟩, hab⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨a', ha', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hab⟩
        · exact ⟨⟨by omega, by omega⟩, ha'⟩
    have hdisj : Disjoint (pairSet p) ((Finset.range p).image (fun a => (a, p))) :=
      Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
        have hb : b < p := (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2)
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        have : b = p := (Prod.mk.inj heq).2.symm; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    have h1 := two_mul_mePairs p
    have h2 := two_mul_mePairs (p + 1)
    have hmul : (p + 1) * (p + 1 - 1) = p * (p - 1) + 2 * p := by
      cases p with | zero => simp | succ m => simp; ring
    omega

noncomputable def edgeEnd (n i : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let p := meP n
  let q := meQ n
  let ePair := ((pairSet p).equivFinOfCardEq (pairSet_card p)).symm
  if h : i / (q * q) < mePairs p then
    ((ePair ⟨i / (q * q), h⟩).val, ((i % (q * q)) / q, (i % (q * q)) % q))
  else ((0, 1), (0, 0))

theorem edgeEnd_spec {n i : ℕ} (hn : 1 ≤ n) (hi : i < n) :
    let e := edgeEnd n i
    e.1.1 < e.1.2 ∧ e.1.2 < meP n ∧ e.2.1 < meQ n ∧ e.2.2 < meQ n := by
  have hcap := me_capacity hn
  have hqpos : 0 < meQ n := Nat.succ_pos _
  have hqq : 0 < meQ n * meQ n := Nat.mul_pos hqpos hqpos
  have hdiv : i / (meQ n * meQ n) < mePairs (meP n) :=
    (Nat.div_lt_iff_lt_mul hqq).mpr (by rw [mul_comm]; exact hi.trans hcap |> fun h => by rw [mul_comm]; exact h)
  dsimp only [edgeEnd]; rw [dite_eq_left hdiv]
  set ePair := ((pairSet (meP n)).equivFinOfCardEq (pairSet_card (meP n))).symm
  have hmem := (ePair ⟨i / (meQ n * meQ n), hdiv⟩).2
  have hlt := (Finset.mem_filter.mp hmem).2
  have hb := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).2
  have hrem := Nat.mod_lt i hqq
  exact ⟨hlt, hb, (Nat.div_lt_iff_lt_mul hqpos).mpr hrem, Nat.mod_lt _ hqpos⟩

theorem edgeEnd_inj {n i j : ℕ} (hn : 1 ≤ n) (hi : i < n) (hj : j < n)
    (heq : edgeEnd n i = edgeEnd n j) : i = j := by
  have hcap := me_capacity hn
  have hqpos : 0 < meQ n := Nat.succ_pos _
  have hqq : 0 < meQ n * meQ n := Nat.mul_pos hqpos hqpos
  have hdi : i / (meQ n * meQ n) < mePairs (meP n) :=
    (Nat.div_lt_iff_lt_mul hqq).mpr (hi.trans hcap)
  have hdj : j / (meQ n * meQ n) < mePairs (meP n) :=
    (Nat.div_lt_iff_lt_mul hqq).mpr (hj.trans hcap)
  dsimp only [edgeEnd] at heq; rw [dite_eq_left hdi, dite_eq_left hdj] at heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  set ePair := ((pairSet (meP n)).equivFinOfCardEq (pairSet_card (meP n))).symm
  have hsub : ePair ⟨i / (meQ n * meQ n), hdi⟩ = ePair ⟨j / (meQ n * meQ n), hdj⟩ := Subtype.ext h1
  have hqeq : i / (meQ n * meQ n) = j / (meQ n * meQ n) := congrArg Fin.val (ePair.injective hsub)
  have hu : (i % (meQ n * meQ n)) / meQ n = (j % (meQ n * meQ n)) / meQ n := congrArg Prod.fst h2
  have hv : (i % (meQ n * meQ n)) % meQ n = (j % (meQ n * meQ n)) % meQ n := congrArg Prod.snd h2
  have hrem : i % (meQ n * meQ n) = j % (meQ n * meQ n) := by
    have ha := Nat.div_add_mod (i % (meQ n * meQ n)) (meQ n)
    have hb := Nat.div_add_mod (j % (meQ n * meQ n)) (meQ n)
    rw [hu, hv] at ha; omega
  have ha := Nat.div_add_mod i (meQ n * meQ n)
  have hb := Nat.div_add_mod j (meQ n * meQ n)
  rw [hqeq, hrem] at ha; omega

-- Modulus-8 flat variable layout with stride S = meStride n
def vEdge (i : ℕ) : ℕ := 8 * i
def vPart (S r u : ℕ) : ℕ := 8 * (r * S + u) + 1
def vInd (r : ℕ) : ℕ := 8 * r + 2
def vRow (S r a : ℕ) : ℕ := 8 * (r * S + a) + 3
def vCol (S r b : ℕ) : ℕ := 8 * (r * S + b) + 4
def vSA (S r a : ℕ) : ℕ := 8 * (r * S + a) + 5
def vSB (S r b : ℕ) : ℕ := 8 * (r * S + b) + 6
def vS1 (i : ℕ) : ℕ := 8 * (2 * i) + 7
def vS2 (i : ℕ) : ℕ := 8 * (2 * i + 1) + 7

/-- Non-recursive 1-level product `AMOI_1(q, z_r)` inside part `r` (`q ≥ 1`, `s = ⌊√q⌋ + 1 ≥ 2`,
    clause count `≤ 2 * q + 6 * Nat.sqrt q`, width `≤ 2`). -/
def amoi1Part (S q r : ℕ) : CNF :=
  let s := Nat.sqrt q + 1
  ((Finset.range q).biUnion fun u =>
    {cl2 (vPart S r u, false) (vRow S r (u / s), true),
     cl2 (vPart S r u, false) (vCol S r (u % s), true)}) ∪
  sinzAmoiCNF (vRow S r) (vSA S r) (vInd r) s ∪
  sinzAmoCNF (vCol S r) (vSB S r) s

theorem amoi1Part_card_le (S q r : ℕ) (hq : 1 ≤ q) :
    (amoi1Part S q r).card ≤ 2 * q + 6 * Nat.sqrt q := by
  dsimp only [amoi1Part]
  set s := Nat.sqrt q + 1
  have hs2 : 2 ≤ s := by have : 1 ≤ Nat.sqrt q := Nat.le_sqrt.mpr (by omega); omega
  have h1 : ((Finset.range q).biUnion fun u =>
      ({cl2 (vPart S r u, false) (vRow S r (u / s), true),
        cl2 (vPart S r u, false) (vCol S r (u % s), true)} : CNF)).card ≤ 2 * q := by
    calc _ ≤ ∑ _u ∈ Finset.range q, 2 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_le_two)
      _ = 2 * q := by simp [mul_comm]
  have h2 := sinzAmoiCNF_card_le (vRow S r) (vSA S r) (vInd r) (by omega : 1 ≤ s)
  have h3 := sinzAmoCNF_card_le (vCol S r) (vSB S r) hs2
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega))

theorem amoi1Part_width {S q r : ℕ} {c : Finset Lit} (hc : c ∈ amoi1Part S q r) : c.card ≤ 3 := by
  dsimp only [amoi1Part] at hc
  rcases Finset.mem_union.mp hc with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hcu⟩
      rcases Finset.mem_insert.mp hcu with rfl | hcu'
      · exact cl2_card _ _
      · rw [Finset.mem_singleton.mp hcu']; exact cl2_card _ _
    · exact sinzAmoiCNF_width h2
  · exact sinzAmoCNF_width h3

theorem amoi1Part_up {φ : CNF} {A : Set Lit} {S q r : ℕ} (hq : 1 ≤ q)
    (hsub : amoi1Part S q r ⊆ φ) :
    (∀ u < q, UPDerive φ A (vPart S r u, true) →
      UPDerive φ A (vInd r, true) ∧ ∀ u' < q, u' ≠ u → UPDerive φ A (vPart S r u', false)) ∧
    (UPDerive φ A (vInd r, false) → ∀ u < q, UPDerive φ A (vPart S r u, false)) := by
  set s := Nat.sqrt q + 1
  have hs2 : 2 ≤ s := by have : 1 ≤ Nat.sqrt q := Nat.le_sqrt.mpr (by omega); omega
  have hqs : q < s * s := Nat.lt_succ_sqrt q
  have hdiv_lt : ∀ {u}, u < q → u / s < s := fun hu =>
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (hu.trans hqs)
  have hgrid : ∀ u < q,
      cl2 (vPart S r u, false) (vRow S r (u / s), true) ∈ φ ∧
      cl2 (vPart S r u, false) (vCol S r (u % s), true) ∈ φ := fun u hu =>
    ⟨hsub (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu, by simp [s]⟩))),
     hsub (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu, by simp [s]⟩)))⟩
  have hsubAmoi : sinzAmoiCNF (vRow S r) (vSA S r) (vInd r) s ⊆ φ := fun c hc =>
    hsub (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
  have hsubAmo : sinzAmoCNF (vCol S r) (vSB S r) s ⊆ φ := fun c hc =>
    hsub (Finset.mem_union_right _ hc)
  have hAmoi := sinzAmoiCNF_up (A := A) (by omega : 1 ≤ s) hsubAmoi
  refine ⟨fun u hu huv => ?_, fun hzF u hu => ?_⟩
  · have hrowT : UPDerive φ A (vRow S r (u / s), true) := upDerive_bin (hgrid u hu).1 (by simpa using huv)
    have hcolT : UPDerive φ A (vCol S r (u % s), true) := upDerive_bin (hgrid u hu).2 (by simpa using huv)
    rcases hAmoi.1 (u / s) (hdiv_lt hu) hrowT with ⟨hzT, hrowF⟩
    refine ⟨hzT, fun u' hu' hne => ?_⟩
    by_cases hdv : u' / s = u / s
    · have hmd : u' % s ≠ u % s := fun h => hne (by
        have h1 := Nat.div_add_mod u' s; have h2 := Nat.div_add_mod u s; rw [hdv, h] at h1; omega)
      have hcolF := sinzAmoCNF_up hs2 hsubAmo (Nat.mod_lt u (by omega)) (Nat.mod_lt u' (by omega)) hmd.symm hcolT
      have hswap : cl2 (vCol S r (u' % s), true) (vPart S r u', false) ∈ φ := by
        simpa [cl2, Finset.pair_comm] using (hgrid u' hu').2
      exact upDerive_bin hswap (by simpa using hcolF)
    · have hrf := hrowF (u' / s) (hdiv_lt hu') hdv
      have hswap : cl2 (vRow S r (u' / s), true) (vPart S r u', false) ∈ φ := by
        simpa [cl2, Finset.pair_comm] using (hgrid u' hu').1
      exact upDerive_bin hswap (by simpa using hrf)
  · have hrf := hAmoi.2 hzF (u / s) (hdiv_lt hu)
    have hswap : cl2 (vRow S r (u / s), true) (vPart S r u, false) ∈ φ := by
      simpa [cl2, Finset.pair_comm] using (hgrid u hu).1
    exact upDerive_bin hswap (by simpa using hrf)

/-- Non-recursive Option A Propagation-Complete 3-CNF `ME_A(n)` on `(range n).image vEdge`. -/
noncomputable def meA (n : ℕ) : CNF :=
  let p := meP n
  let q := meQ n
  let S := meStride n
  ((Finset.range n).biUnion fun i =>
    let e := edgeEnd n i
    {cl2 (vEdge i, false) (vPart S e.1.1 e.2.1, true),
     cl2 (vEdge i, false) (vPart S e.1.2 e.2.2, true)}) ∪
  ((Finset.range p).biUnion fun r => amoi1Part S q r) ∪
  sinzAtMost2CNF vInd vS1 vS2 p

theorem meA_width {n : ℕ} {c : Finset Lit} (hc : c ∈ meA n) : c.card ≤ 3 := by
  dsimp only [meA] at hc
  rcases Finset.mem_union.mp hc with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hci⟩
      rcases Finset.mem_insert.mp hci with rfl | hci'
      · exact cl2_card _ _
      · rw [Finset.mem_singleton.mp hci']; exact cl2_card _ _
    · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hcr⟩
      exact amoi1Part_width hcr
  · exact sinzAtMost2CNF_width h3

theorem meA_card_le {n : ℕ} (hn : 1 ≤ n) :
    (meA n).card ≤ 2 * n + 2 * meP n * meQ n + 6 * meP n * Nat.sqrt (meQ n) + (5 * meP n - 10) := by
  dsimp only [meA]
  have hp3 : 3 ≤ meP n := by unfold meP; have := ceilRoot6_pos hn; omega
  have hq1 : 1 ≤ meQ n := Nat.succ_pos _
  have h1 : ((Finset.range n).biUnion fun i =>
      ({cl2 (vEdge i, false) (vPart (meStride n) (edgeEnd n i).1.1 (edgeEnd n i).2.1, true),
        cl2 (vEdge i, false) (vPart (meStride n) (edgeEnd n i).1.2 (edgeEnd n i).2.2, true)} : CNF)).card ≤
      2 * n := by
    calc _ ≤ ∑ _i ∈ Finset.range n, 2 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_le_two)
      _ = 2 * n := by simp [mul_comm]
  have h2 : ((Finset.range (meP n)).biUnion fun r => amoi1Part (meStride n) (meQ n) r).card ≤
      meP n * (2 * meQ n + 6 * Nat.sqrt (meQ n)) := by
    calc _ ≤ ∑ r ∈ Finset.range (meP n), (amoi1Part (meStride n) (meQ n) r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range (meP n), (2 * meQ n + 6 * Nat.sqrt (meQ n)) :=
            Finset.sum_le_sum fun r _ => amoi1Part_card_le _ _ r hq1
      _ = meP n * (2 * meQ n + 6 * Nat.sqrt (meQ n)) := by simp
  have h3 := sinzAtMost2CNF_card_le vInd vS1 vS2 hp3
  set A1 : CNF := (Finset.range n).biUnion fun i =>
    {cl2 (vEdge i, false) (vPart (meStride n) (edgeEnd n i).1.1 (edgeEnd n i).2.1, true),
     cl2 (vEdge i, false) (vPart (meStride n) (edgeEnd n i).1.2 (edgeEnd n i).2.2, true)}
  set A2 : CNF := (Finset.range (meP n)).biUnion fun r => amoi1Part (meStride n) (meQ n) r
  set A3 : CNF := sinzAtMost2CNF vInd vS1 vS2 (meP n)
  have hu : (A1 ∪ A2 ∪ A3).card ≤ A1.card + A2.card + A3.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hmul : meP n * (2 * meQ n + 6 * Nat.sqrt (meQ n)) =
      2 * meP n * meQ n + 6 * meP n * Nat.sqrt (meQ n) := by ring
  omega

theorem meA_up {n : ℕ} (hn : 1 ≤ n) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    UPDerive (meA n) {(vEdge i, true)} (vEdge j, false) := by
  have hp3 : 3 ≤ meP n := by unfold meP; have := ceilRoot6_pos hn; omega
  have hq1 : 1 ≤ meQ n := Nat.succ_pos _
  set S := meStride n
  have hEdge : ∀ k < n,
      cl2 (vEdge k, false) (vPart S (edgeEnd n k).1.1 (edgeEnd n k).2.1, true) ∈ meA n ∧
      cl2 (vEdge k, false) (vPart S (edgeEnd n k).1.2 (edgeEnd n k).2.2, true) ∈ meA n := fun k hk =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, by simp [S]⟩)),
     Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, by simp [S]⟩))⟩
  have hPart : ∀ r < meP n, amoi1Part S (meQ n) r ⊆ meA n := fun r hr c hc =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, hc⟩))
  have hAm2 : sinzAtMost2CNF vInd vS1 vS2 (meP n) ⊆ meA n := fun c hc => Finset.mem_union_right _ hc
  have hxi : UPDerive (meA n) {(vEdge i, true)} (vEdge i, true) := UPDerive.assump (Set.mem_singleton _)
  have hei := edgeEnd_spec hn hi
  have hej := edgeEnd_spec hn hj
  set ai := (edgeEnd n i).1.1; set bi := (edgeEnd n i).1.2
  set ui := (edgeEnd n i).2.1; set vi := (edgeEnd n i).2.2
  set aj := (edgeEnd n j).1.1; set bj := (edgeEnd n j).1.2
  set uj := (edgeEnd n j).2.1; set vj := (edgeEnd n j).2.2
  have hvai : UPDerive (meA n) {(vEdge i, true)} (vPart S ai ui, true) :=
    upDerive_bin (hEdge i hi).1 (by simpa using hxi)
  have hvbi : UPDerive (meA n) {(vEdge i, true)} (vPart S bi vi, true) :=
    upDerive_bin (hEdge i hi).2 (by simpa using hxi)
  rcases (amoi1Part_up hq1 (hPart ai (hei.1.trans hei.2.1))).1 ui hei.2.2.1 hvai with ⟨hzai, hnot_ai⟩
  rcases (amoi1Part_up hq1 (hPart bi hei.2.1)).1 vi hei.2.2.2 hvbi with ⟨hzbi, hnot_bi⟩
  have hkill1 : UPDerive (meA n) {(vEdge i, true)} (vPart S aj uj, false) →
      UPDerive (meA n) {(vEdge i, true)} (vEdge j, false) := fun h => by
    have hswap : cl2 (vPart S aj uj, true) (vEdge j, false) ∈ meA n := by
      simpa [cl2, Finset.pair_comm] using (hEdge j hj).1
    exact upDerive_bin hswap (by simpa using h)
  have hkill2 : UPDerive (meA n) {(vEdge i, true)} (vPart S bj vj, false) →
      UPDerive (meA n) {(vEdge i, true)} (vEdge j, false) := fun h => by
    have hswap : cl2 (vPart S bj vj, true) (vEdge j, false) ∈ meA n := by
      simpa [cl2, Finset.pair_comm] using (hEdge j hj).2
    exact upDerive_bin hswap (by simpa using h)
  by_cases haj_out : aj ≠ ai ∧ aj ≠ bi
  · have hzajF := sinzAtMost2CNF_up hp3 hAm2 hei.1 hei.2.1 (hej.1.trans hej.2.1) haj_out.1 haj_out.2 hzai hzbi
    exact hkill1 ((amoi1Part_up hq1 (hPart aj (hej.1.trans hej.2.1))).2 hzajF uj hej.2.2.1)
  · by_cases hbj_out : bj ≠ ai ∧ bj ≠ bi
    · have hzbjF := sinzAtMost2CNF_up hp3 hAm2 hei.1 hei.2.1 hej.2.1 hbj_out.1 hbj_out.2 hzai hzbi
      exact hkill2 ((amoi1Part_up hq1 (hPart bj hej.2.1)).2 hzbjF vj hej.2.2.2)
    · have hpair_eq : aj = ai ∧ bj = bi := by omega
      have hne_uv : uj ≠ ui ∨ vj ≠ vi := by
        by_contra hboth; push Not at hboth
        exact hij (edgeEnd_inj hn hi hj (Prod.ext (Prod.ext hpair_eq.1.symm hpair_eq.2.symm)
          (Prod.ext hboth.1.symm hboth.2.symm)))
      rcases hne_uv with hu | hv
      · exact hkill1 (hpair_eq.1.symm ▸ hnot_ai uj hej.2.2.1 hu)
      · exact hkill2 (hpair_eq.2.symm ▸ hnot_bi vj hej.2.2.2 hv)

theorem meA_isAmoEnc {n : ℕ} (hn : 1 ≤ n) :
    IsAmoEnc ((Finset.range n).image vEdge) (meA n) := by
  have hp3 : 3 ≤ meP n := by unfold meP; have := ceilRoot6_pos hn; omega
  have hq1 : 1 ≤ meQ n := Nat.succ_pos _
  set S := meStride n
  set s := Nat.sqrt (meQ n) + 1
  have hqS : meQ n < S := by show meQ n < meStride n; unfold meStride; omega
  have hsS : s < S := by
    have : Nat.sqrt (meQ n) ≤ meQ n := Nat.sqrt_le_self _
    show Nat.sqrt (meQ n) + 1 < meStride n; unfold meStride; omega
  intro τ
  constructor
  · intro hamo
    by_cases hex : ∃ i < n, τ (vEdge i) = true
    · rcases hex with ⟨i, hi, hiT⟩
      have huniq : ∀ k < n, τ (vEdge k) = decide (k = i) := fun k hk => by
        by_cases hki : k = i
        · subst hki; simp [hiT]
        · simp only [decide_eq_false hki]
          by_contra hkt
          have hkT : τ (vEdge k) = true := by cases h : τ (vEdge k) <;> simp_all
          have hsub : ({vEdge i, vEdge k} : Finset Var) ⊆ ((Finset.range n).image vEdge).filter (fun v => τ v = true) := by
            intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi), hiT⟩
            · rw [Finset.mem_singleton.mp hv']
              exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk), hkT⟩
          have hne : vEdge i ≠ vEdge k := fun h => hki (by unfold vEdge at h; omega)
          have h2 : 2 ≤ (((Finset.range n).image vEdge).filter (fun v => τ v = true)).card :=
            (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
          exact absurd (h2.trans hamo) (by decide)
      have hei := edgeEnd_spec hn hi
      set a := (edgeEnd n i).1.1; set b := (edgeEnd n i).1.2
      set u := (edgeEnd n i).2.1; set v := (edgeEnd n i).2.2
      let σ : Var → Bool := fun x =>
        let m := x / 8
        let r := m / S; let idx := m % S
        match x % 8 with
        | 0 => decide (m = i)
        | 1 => decide ((r = a ∧ idx = u) ∨ (r = b ∧ idx = v))
        | 2 => decide (m = a ∨ m = b)
        | 3 => if r = a then decide (idx = u / s) else if r = b then decide (idx = v / s) else false
        | 4 => if r = a then decide (idx = u % s) else if r = b then decide (idx = v % s) else false
        | 5 => if r = a then decide (u / s ≤ idx) else if r = b then decide (v / s ≤ idx) else false
        | 6 => if r = a then decide (u % s ≤ idx) else if r = b then decide (v % s ≤ idx) else false
        | 7 => if m % 2 = 0 then decide (a ≤ m / 2) else decide (b - 1 ≤ m / 2)
        | _ => false
      have hdivS : ∀ r idx, idx < S → (r * S + idx) / S = r ∧ (r * S + idx) % S = idx := fun r idx hidx =>
        ⟨by rw [mul_comm, Nat.mul_add_div (by omega : 0 < S), Nat.div_eq_of_lt hidx, add_zero],
         by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx]⟩
      have hσEdge : ∀ k, σ (vEdge k) = decide (k = i) := fun k => by
        dsimp only [σ, vEdge]; rw [show 8 * k % 8 = 0 by omega, show 8 * k / 8 = k by omega]; rfl
      have hσPart : ∀ r k, k < S → σ (vPart S r k) = decide ((r = a ∧ k = u) ∨ (r = b ∧ k = v)) := fun r k hk => by
        dsimp only [σ, vPart]; rw [show (8 * (r * S + k) + 1) % 8 = 1 by omega, show (8 * (r * S + k) + 1) / 8 = r * S + k by omega,
          (hdivS r k hk).1, (hdivS r k hk).2]; rfl
      have hσInd : ∀ r, σ (vInd r) = decide (r = a ∨ r = b) := fun r => by
        dsimp only [σ, vInd]; rw [show (8 * r + 2) % 8 = 2 by omega, show (8 * r + 2) / 8 = r by omega]; rfl
      have hσS1 : ∀ k, σ (vS1 k) = decide (a ≤ k) := fun k => by
        dsimp only [σ, vS1]; rw [show (8 * (2 * k) + 7) % 8 = 7 by omega, show (8 * (2 * k) + 7) / 8 = 2 * k by omega,
          show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]; rfl
      have hσS2 : ∀ k, σ (vS2 k) = decide (b - 1 ≤ k) := fun k => by
        dsimp only [σ, vS2]; rw [show (8 * (2 * k + 1) + 7) % 8 = 7 by omega, show (8 * (2 * k + 1) + 7) / 8 = 2 * k + 1 by omega,
          show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]; rfl
      refine ⟨σ, fun x hx => ?_, fun c hc => ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [hσEdge k, huniq k (Finset.mem_range.mp hk)]
      · dsimp only [meA] at hc
        rcases Finset.mem_union.mp hc with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨k, hk, hck⟩
            rcases Finset.mem_insert.mp hck with rfl | hck'
            · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, hσEdge]
              by_cases hki : k = i
              · subst hki; right; rw [hσPart a u (hei.2.2.1.trans hqS)]; simp
              · left; simp [hki]
            · rw [Finset.mem_singleton.mp hck', satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos, hσEdge]
              by_cases hki : k = i
              · subst hki; right; rw [hσPart b v (hei.2.2.2.trans hqS)]; simp
              · left; simp [hki]
          · rcases Finset.mem_biUnion.mp h2 with ⟨r, hr, hcr⟩
            dsimp only [amoi1Part] at hcr
            have hRow : ∀ k < S, σ (vRow S r k) = if r = a then decide (k = u / s) else if r = b then decide (k = v / s) else false := fun k hk => by
              dsimp only [σ, vRow]; rw [show (8 * (r * S + k) + 3) % 8 = 3 by omega, show (8 * (r * S + k) + 3) / 8 = r * S + k by omega,
                (hdivS r k hk).1, (hdivS r k hk).2]; rfl
            have hCol : ∀ k < S, σ (vCol S r k) = if r = a then decide (k = u % s) else if r = b then decide (k = v % s) else false := fun k hk => by
              dsimp only [σ, vCol]; rw [show (8 * (r * S + k) + 4) % 8 = 4 by omega, show (8 * (r * S + k) + 4) / 8 = r * S + k by omega,
                (hdivS r k hk).1, (hdivS r k hk).2]; rfl
            have hSA : ∀ k < S, σ (vSA S r k) = if r = a then decide (u / s ≤ k) else if r = b then decide (v / s ≤ k) else false := fun k hk => by
              dsimp only [σ, vSA]; rw [show (8 * (r * S + k) + 5) % 8 = 5 by omega, show (8 * (r * S + k) + 5) / 8 = r * S + k by omega,
                (hdivS r k hk).1, (hdivS r k hk).2]; rfl
            have hSB : ∀ k < S, σ (vSB S r k) = if r = a then decide (u % s ≤ k) else if r = b then decide (v % s ≤ k) else false := fun k hk => by
              dsimp only [σ, vSB]; rw [show (8 * (r * S + k) + 6) % 8 = 6 by omega, show (8 * (r * S + k) + 6) / 8 = r * S + k by omega,
                (hdivS r k hk).1, (hdivS r k hk).2]; rfl
            have hab : a ≠ b := ne_of_lt hei.1
            have hdiv_lt : ∀ {w}, w < meQ n → w / s < s := fun hw =>
              (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (hw.trans (Nat.lt_succ_sqrt _))
            rcases Finset.mem_union.mp hcr with h12' | h3'
            · rcases Finset.mem_union.mp h12' with h1' | h2'
              · rcases Finset.mem_biUnion.mp h1' with ⟨w, hw, hcw⟩
                have hwq : w < meQ n := Finset.mem_range.mp hw
                rcases Finset.mem_insert.mp hcw with rfl | hcw'
                · rw [satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos]
                  rw [hσPart r w (hwq.trans hqS), hRow (w / s) ((hdiv_lt hwq).trans hsS)]
                  by_cases hra : r = a
                  · subst hra; by_cases hwu : w = u <;> simp [hwu, hab]
                  · by_cases hrb : r = b
                    · subst hrb; by_cases hwv : w = v <;> simp [hwv, hra]
                    · simp [hra, hrb]
                · rw [Finset.mem_singleton.mp hcw', satClause_cl2]; simp only [evalLit_neg_var, evalLit_pos]
                  rw [hσPart r w (hwq.trans hqS), hCol (w % s) ((Nat.mod_lt w (Nat.succ_pos _)).trans hsS)]
                  by_cases hra : r = a
                  · subst hra; by_cases hwu : w = u <;> simp [hwu, hab]
                  · by_cases hrb : r = b
                    · subst hrb; by_cases hwv : w = v <;> simp [hwv, hra]
                    · simp [hra, hrb]
              · refine sinzAmoiCNF_sat (by omega : 1 ≤ s) ?_ c h2'
                by_cases hra : r = a
                · right; refine ⟨u / s, hdiv_lt hei.2.2.1,
                    fun k hk => by rw [hRow k (hk.trans hsS), ite_eq_left hra],
                    fun k hk => by rw [hSA k (hk.trans hsS), ite_eq_left hra],
                    by rw [hσInd]; simp [hra]⟩
                · by_cases hrb : r = b
                  · right; refine ⟨v / s, hdiv_lt hei.2.2.2,
                      fun k hk => by rw [hRow k (hk.trans hsS), ite_eq_right hra, ite_eq_left hrb],
                      fun k hk => by rw [hSA k (hk.trans hsS), ite_eq_right hra, ite_eq_left hrb],
                      by rw [hσInd]; simp [hrb]⟩
                  · left; exact ⟨fun k hk => by rw [hRow k (hk.trans hsS), ite_eq_right hra, ite_eq_right hrb],
                      fun k hk => by rw [hSA k (hk.trans hsS), ite_eq_right hra, ite_eq_right hrb],
                      by rw [hσInd]; simp [hra, hrb]⟩
            · have hs2 : 2 ≤ s := by have : 1 ≤ Nat.sqrt (meQ n) := Nat.le_sqrt.mpr hq1; omega
              refine sinzAmoCNF_sat hs2 ?_ c h3'
              by_cases hra : r = a
              · right; refine ⟨u % s, Nat.mod_lt u (Nat.succ_pos _),
                  fun k hk => by rw [hCol k (hk.trans hsS), ite_eq_left hra],
                  fun k hk => by rw [hSB k (hk.trans hsS), ite_eq_left hra]⟩
              · by_cases hrb : r = b
                · right; refine ⟨v % s, Nat.mod_lt v (Nat.succ_pos _),
                    fun k hk => by rw [hCol k (hk.trans hsS), ite_eq_right hra, ite_eq_left hrb],
                    fun k hk => by rw [hSB k (hk.trans hsS), ite_eq_right hra, ite_eq_left hrb]⟩
                · left; exact ⟨fun k hk => by rw [hCol k (hk.trans hsS), ite_eq_right hra, ite_eq_right hrb],
                    fun k hk => by rw [hSB k (hk.trans hsS), ite_eq_right hra, ite_eq_right hrb]⟩
        · exact sinzAtMost2CNF_sat hp3 (Or.inr ⟨a, b, hei.1, hei.2.1, hσInd, hσS1, hσS2⟩) c h3
    · push Not at hex
      refine ⟨fun _ => false, fun x hx => ?_, fun c hc => ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        cases h : τ (vEdge k); rfl; exact absurd h (hex k (Finset.mem_range.mp hk))
      · dsimp only [meA] at hc
        rcases Finset.mem_union.mp hc with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨k, _, hck⟩
            rcases Finset.mem_insert.mp hck with rfl | hck'
            · rw [satClause_cl2]; left; rfl
            · rw [Finset.mem_singleton.mp hck', satClause_cl2]; left; rfl
          · rcases Finset.mem_biUnion.mp h2 with ⟨r, _, hcr⟩
            dsimp only [amoi1Part] at hcr
            have hs2 : 2 ≤ s := by have : 1 ≤ Nat.sqrt (meQ n) := Nat.le_sqrt.mpr hq1; omega
            rcases Finset.mem_union.mp hcr with h12' | h3'
            · rcases Finset.mem_union.mp h12' with h1' | h2'
              · rcases Finset.mem_biUnion.mp h1' with ⟨_, _, hcw⟩
                rcases Finset.mem_insert.mp hcw with rfl | hcw'
                · rw [satClause_cl2]; left; rfl
                · rw [Finset.mem_singleton.mp hcw', satClause_cl2]; left; rfl
              · exact sinzAmoiCNF_sat (by omega : 1 ≤ s) (Or.inl ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩) c h2'
            · exact sinzAmoCNF_sat hs2 (Or.inl ⟨fun _ _ => rfl, fun _ _ => rfl⟩) c h3'
        · exact sinzAtMost2CNF_sat hp3 (Or.inl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩) c h3
  · rintro ⟨σ, hEq, hSat⟩
    by_contra hgt1
    simp only [AtMostOne, AtMostK, not_le] at hgt1
    rcases Finset.one_lt_card.mp hgt1 with ⟨x, hx, y, hy, hxy⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hxy (congrArg vEdge h)
    have hσi : σ (vEdge i) = true := by rw [hEq _ (Finset.mem_filter.mp hx).1]; exact (Finset.mem_filter.mp hx).2
    have hσj : σ (vEdge j) = true := by rw [hEq _ (Finset.mem_filter.mp hy).1]; exact (Finset.mem_filter.mp hy).2
    have hder := meA_up hn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    have hbot := upDerive_sound hder hSat (fun a ha => by rw [Set.mem_singleton_iff.mp ha]; simpa using hσi)
    simp [hσj] at hbot

theorem meA_isPropComplete {n : ℕ} (hn : 1 ≤ n) :
    IsPropComplete ((Finset.range n).image vEdge) (meA n) := by
  refine isPropComplete_of_amo_unit (meA_isAmoEnc hn) (fun x hx y hy hxy => ?_)
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
  exact meA_up hn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (fun h => hxy (congrArg vEdge h))

/-- **Main Theorem 2 (KSV 2019 Question 7.1 Unconditional Negative Resolution & 2-CNF vs 3-CNF Separation):**
    For every `n ≥ 4_826_810 (= 13^6 + 1)`, the non-recursive 3-CNF `meA n` is a propagation-complete
    (verbatim KPS Def. 2 over `lit(X)`) encoding of `AtMostOne` on `n` inputs strictly smaller than
    `P2 n` (hence strictly smaller than EVERY width-`≤ 2` CNF encoding of `AtMostOne`). Independently
    certified sharp thresholds (`verify/two_cnf_amo_verify.py`): `N_0 = 417,962` (Lean's
    `floor-sqrt+1` `amoi1Part` bound `2q + 6⌊√q⌋`) and `446,892` (`ceil-sqrt` `AMOI_1` bound `2q + 6⌊√q⌋ + 2`). -/
theorem ksv2019_strict_separation {n : ℕ} (hn : 4_826_810 ≤ n) :
    let X := (Finset.range n).image vEdge
    X.card = n ∧
    (∀ c ∈ meA n, c.card ≤ 3) ∧
    IsAmoEnc X (meA n) ∧
    IsPropComplete X (meA n) ∧
    (meA n).card < P2 n := by
  have hn1 : 1 ≤ n := by omega
  have hXcard : ((Finset.range n).image vEdge).card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => by unfold vEdge at h; omega), Finset.card_range]
  refine ⟨hXcard, fun _ hc => meA_width hc, meA_isAmoEnc hn1, meA_isPropComplete hn1, ?_⟩
  set k := ceilRoot6 n
  set p := meP n
  set me := mePairs p
  set q := meQ n
  have hk14 : 14 ≤ k := ceilRoot6_ge_of_gt (m := 13) (by omega)
  have hp_eq : p = k + 2 := rfl
  have hme2 : 2 * me = p * (p - 1) := two_mul_mePairs p
  have hkm1_lt : (k - 1) ^ 6 < n := ceilRoot6_pred_pow_lt hn1
  have hnk_le : n ≤ k ^ 6 := le_ceilRoot6_pow n
  have hsqn_ge : (k - 1) ^ 3 ≤ Nat.sqrt n :=
    Nat.le_sqrt.mpr (by have hpow : (k - 1) ^ 3 * (k - 1) ^ 3 = (k - 1) ^ 6 := (by ring); rw [hpow]; exact le_of_lt hkm1_lt)
  -- (1) 2 * p * Nat.sqrt (n / me) ≤ 3 * Nat.sqrt n + 2
  have hterm1 : 2 * p * Nat.sqrt (n / me) ≤ 3 * Nat.sqrt n + 2 := by
    have hsq_le : (Nat.sqrt (n / me)) ^ 2 ≤ n / me := by
      have := Nat.sqrt_le (n / me); nlinarith
    have hmul_div : me * (n / me) ≤ n := Nat.mul_div_le n me
    have h8p : 8 * p ≤ 9 * (p - 1) := by omega
    have hlhs_mul : (2 * p * Nat.sqrt (n / me)) ^ 2 * (p - 1) ≤ 9 * (p - 1) * n := by
      calc (2 * p * Nat.sqrt (n / me)) ^ 2 * (p - 1)
          = 4 * p * (p * (p - 1)) * (Nat.sqrt (n / me)) ^ 2 := by ring
        _ = 8 * p * (me * (Nat.sqrt (n / me)) ^ 2) := by rw [← hme2]; ring
        _ ≤ 8 * p * (me * (n / me)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsq_le)
        _ ≤ 8 * p * n := Nat.mul_le_mul_left _ hmul_div
        _ ≤ 9 * (p - 1) * n := Nat.mul_le_mul_right n h8p
    have hsq_bound : (2 * p * Nat.sqrt (n / me)) ^ 2 ≤ 9 * n :=
      Nat.le_of_mul_le_mul_right (by linarith : (2 * p * Nat.sqrt (n / me)) ^ 2 * (p - 1) ≤ (9 * n) * (p - 1)) (by omega)
    have hlt_sq : (2 * p * Nat.sqrt (n / me)) ^ 2 < (3 * Nat.sqrt n + 3) ^ 2 := by
      have := Nat.lt_succ_sqrt n; nlinarith
    nlinarith
  -- (2) 2 * Nat.sqrt q ≤ 3 * k
  have hterm2 : 2 * Nat.sqrt q ≤ 3 * k := by
    have hdiv_le : n / me ≤ 2 * k ^ 4 := by
      have h1 : 2 * me * (n / me) ≤ 2 * k ^ 6 := by
        have := Nat.mul_div_le n me; nlinarith
      have h2 : k ^ 2 ≤ 2 * me := by
        rw [hme2, hp_eq]
        have hp1 : k + 2 - 1 = k + 1 := by omega
        rw [hp1]; nlinarith
      have h3 : k ^ 2 * (n / me) ≤ k ^ 2 * (2 * k ^ 4) :=
        (Nat.mul_le_mul_right _ h2).trans (by linarith : 2 * me * (n / me) ≤ k ^ 2 * (2 * k ^ 4))
      exact Nat.le_of_mul_le_mul_left h3 (by nlinarith)
    have hsq_lt : (4 * Nat.sqrt (n / me)) ^ 2 < (9 * k ^ 2 - 4) ^ 2 := by
      have h1 : (Nat.sqrt (n / me)) ^ 2 ≤ n / me := by have := Nat.sqrt_le (n / me); nlinarith
      have h4le : 4 ≤ 9 * k ^ 2 := by nlinarith
      zify [h4le]
      have h1z : ((Nat.sqrt (n / me) : ℤ)) ^ 2 ≤ (n / me : ℤ) := by exact_mod_cast h1
      have hdz : (n / me : ℤ) ≤ 2 * (k : ℤ) ^ 4 := by exact_mod_cast hdiv_le
      nlinarith
    have h4q : 4 * q ≤ 9 * k ^ 2 := by
      have hlt : 4 * Nat.sqrt (n / me) < 9 * k ^ 2 - 4 := by nlinarith
      change 4 * (Nat.sqrt (n / me) + 1) ≤ 9 * k ^ 2
      have : 4 ≤ 9 * k ^ 2 := by nlinarith
      omega
    have hsqq : (2 * Nat.sqrt q) ^ 2 ≤ (3 * k) ^ 2 := by
      have := Nat.sqrt_le q; nlinarith
    nlinarith
  -- (3) Combine with potH lower bound: 2n + 4*Nat.sqrt n ≤ P2 n + 10
  have hpot_ge : 4 * Nat.sqrt n ≤ potH n + 1 := by
    dsimp only [potH]; split_ifs <;> omega
  have hP2_lb : 2 * n + 4 * Nat.sqrt n ≤ P2 n + 10 := by
    have := P2_potH_lower_bound hn1; omega
  have hme_ub : (meA n).card ≤ 2 * n + 2 * p * q + 6 * p * Nat.sqrt q + (5 * p - 10) := meA_card_le hn1
  have h6p : 6 * p * Nat.sqrt q ≤ 9 * p * k := by
    have : 6 * p * Nat.sqrt q = 3 * p * (2 * Nat.sqrt q) := by ring
    nlinarith
  have hpoly : 9 * p * k + 7 * p + 2 < (k - 1) ^ 3 := by
    set d := k - 14
    have hkd : k = d + 14 := by omega
    have hpd : p = d + 16 := by omega
    have hkm1 : k - 1 = d + 13 := by omega
    rw [hkm1, hkd, hpd]
    have hid : (d + 13) ^ 3 = 9 * (d + 16) * (d + 14) + 7 * (d + 16) + 2 +
        (d ^ 3 + 30 * d ^ 2 + 230 * d + 67) := by ring
    omega
  have h2pq : 2 * p * q = 2 * p * Nat.sqrt (n / me) + 2 * p := by
    change 2 * p * (Nat.sqrt (n / me) + 1) = _; ring
  have h5p : 5 * p - 10 + 10 = 5 * p := by omega
  omega

/-- Explicit KPS Theorem 1 asymptotic upper bound for non-recursive `meA n` (`∀ n ≥ 1`):
    `|ME_A(n)| ≤ 2n + 2√(2n) + 51 ⌈n^{1/6}⌉^2 = 2n + 2√(2n) + O(n^{1/3})`. -/
theorem meA_asymptotic_ub {n : ℕ} (hn : 1 ≤ n) :
    ((meA n).card : ℝ) ≤ 2 * (n : ℝ) + 2 * Real.sqrt (2 * (n : ℝ)) + 51 * (ceilRoot6 n : ℝ) ^ 2 := by
  set k := ceilRoot6 n
  set p := meP n
  set me := mePairs p
  set q := meQ n
  have hk1 : 1 ≤ k := ceilRoot6_pos hn
  have hp_eq : p = k + 2 := rfl
  have hme2 : 2 * me = p * (p - 1) := two_mul_mePairs p
  have hnk_le : n ≤ k ^ 6 := le_ceilRoot6_pow n
  have hme_ub : (meA n).card ≤ 2 * n + 2 * p * q + 6 * p * Nat.sqrt q + 5 * p := by
    have h0 : (meA n).card ≤ 2 * n + 2 * p * q + 6 * p * Nat.sqrt q + (5 * p - 10) := meA_card_le hn
    omega
  have h2sqq : 2 * Nat.sqrt q ≤ 3 * k := by
    by_cases hk1_eq : k = 1
    · have hn1 : n = 1 := by have : n ≤ 1 ^ 6 := hk1_eq ▸ hnk_le; omega
      have hme3 : me = 3 := by
        have h3 : p = 3 := by omega
        rw [h3] at hme2; omega
      have hq1 : q = 1 := by
        change Nat.sqrt (n / me) + 1 = 1
        rw [hn1, hme3]; norm_num
      rw [hq1, hk1_eq]; norm_num
    · have hk2 : 2 ≤ k := by omega
      have hdiv_le : n / me ≤ 2 * k ^ 4 := by
        have h1 : 2 * me * (n / me) ≤ 2 * k ^ 6 := by have := Nat.mul_div_le n me; nlinarith
        have h2 : k ^ 2 ≤ 2 * me := by
          rw [hme2, hp_eq]; have hsub : k + 2 - 1 = k + 1 := (by omega); rw [hsub]; nlinarith
        have h3 : k ^ 2 * (n / me) ≤ k ^ 2 * (2 * k ^ 4) :=
          (Nat.mul_le_mul_right _ h2).trans (by linarith : 2 * me * (n / me) ≤ k ^ 2 * (2 * k ^ 4))
        exact Nat.le_of_mul_le_mul_left h3 (by nlinarith)
      have hsq_lt : (4 * Nat.sqrt (n / me)) ^ 2 < (9 * k ^ 2 - 4) ^ 2 := by
        have h1 : (Nat.sqrt (n / me)) ^ 2 ≤ n / me := by have := Nat.sqrt_le (n / me); nlinarith
        have h4le : 4 ≤ 9 * k ^ 2 := by nlinarith
        zify [h4le]
        have h1z : ((Nat.sqrt (n / me) : ℤ)) ^ 2 ≤ (n / me : ℤ) := by exact_mod_cast h1
        have hdz : (n / me : ℤ) ≤ 2 * (k : ℤ) ^ 4 := by exact_mod_cast hdiv_le
        have hkz : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
        have hgap : (49 : ℤ) * (k : ℤ) ^ 4 - 72 * (k : ℤ) ^ 2 + 16 > 0 := by
          have : (4 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have h4q : 4 * q ≤ 9 * k ^ 2 := by
        have hlt : 4 * Nat.sqrt (n / me) < 9 * k ^ 2 - 4 := by nlinarith
        change 4 * (Nat.sqrt (n / me) + 1) ≤ 9 * k ^ 2
        have : 4 ≤ 9 * k ^ 2 := by nlinarith
        omega
      have hsqq : (2 * Nat.sqrt q) ^ 2 ≤ (3 * k) ^ 2 := by have := Nat.sqrt_le q; nlinarith
      nlinarith
  have hterm1 : (2 * p * Nat.sqrt (n / me) : ℝ) ≤ 2 * Real.sqrt (2 * (n : ℝ)) + 3 * (k : ℝ) ^ 2 := by
    have hpm1_eq : ((p - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      have : p - 1 = k + 1 := by omega
      exact_mod_cast this
    have hsq_le : (Nat.sqrt (n / me)) ^ 2 ≤ n / me := by have := Nat.sqrt_le (n / me); nlinarith
    have hmul_div : me * (n / me) ≤ n := Nat.mul_div_le n me
    have hprod : (2 * p * Nat.sqrt (n / me)) ^ 2 * (p - 1) ≤ 8 * p * n := by
      calc (2 * p * Nat.sqrt (n / me)) ^ 2 * (p - 1)
          = 4 * p * (p * (p - 1)) * (Nat.sqrt (n / me)) ^ 2 := by ring
        _ = 8 * p * (me * (Nat.sqrt (n / me)) ^ 2) := by rw [← hme2]; ring
        _ ≤ 8 * p * (me * (n / me)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsq_le)
        _ ≤ 8 * p * n := Nat.mul_le_mul_left _ hmul_div
    have hprodR : ((2 * p * Nat.sqrt (n / me) : ℝ)) ^ 2 * ((k : ℝ) + 1) ≤ 8 * ((k : ℝ) + 2) * (n : ℝ) := by
      rw [← hpm1_eq]
      have hpR : (p : ℝ) = (k : ℝ) + 2 := by exact_mod_cast hp_eq
      rw [← hpR]; exact_mod_cast hprod
    have h2s_le : 2 * Real.sqrt (2 * (n : ℝ)) ≤ 3 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) := by
      have hsq : (2 * Real.sqrt (2 * (n : ℝ))) ^ 2 ≤ (3 * (k : ℝ) ^ 2 * ((k : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
        have hnkR : (n : ℝ) ≤ (k : ℝ) ^ 6 := by exact_mod_cast hnk_le
        have hpolyR : (3 * (k : ℝ) ^ 2 * ((k : ℝ) + 1)) ^ 2 =
            8 * (k : ℝ) ^ 6 + (k : ℝ) ^ 6 + 18 * (k : ℝ) ^ 5 + 9 * (k : ℝ) ^ 4 := by ring
        rw [hpolyR]
        have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 6 + 18 * (k : ℝ) ^ 5 + 9 * (k : ℝ) ^ 4 := by positivity
        linarith
      have hle_abs := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle_abs
      exact hle_abs
    have hquad : 8 * ((k : ℝ) + 2) * (n : ℝ) ≤
        (2 * Real.sqrt (2 * (n : ℝ)) + 3 * (k : ℝ) ^ 2) ^ 2 * ((k : ℝ) + 1) := by
      have hsq2 : (Real.sqrt (2 * (n : ℝ))) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
      have h8n : 8 * (n : ℝ) ≤ 6 * Real.sqrt (2 * (n : ℝ)) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) := by
        have hprod2 : (2 * Real.sqrt (2 * (n : ℝ))) * (2 * Real.sqrt (2 * (n : ℝ))) ≤
            (3 * (k : ℝ) ^ 2 * ((k : ℝ) + 1)) * (2 * Real.sqrt (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h2s_le (by positivity)
        have hl : (2 * Real.sqrt (2 * (n : ℝ))) * (2 * Real.sqrt (2 * (n : ℝ))) = 8 * (n : ℝ) := by
          calc _ = 4 * (Real.sqrt (2 * (n : ℝ))) ^ 2 := by ring
            _ = 4 * (2 * (n : ℝ)) := by rw [hsq2]
            _ = 8 * (n : ℝ) := by ring
        have hr : (3 * (k : ℝ) ^ 2 * ((k : ℝ) + 1)) * (2 * Real.sqrt (2 * (n : ℝ))) =
            6 * Real.sqrt (2 * (n : ℝ)) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) := by ring
        linarith
      have hexp : (2 * Real.sqrt (2 * (n : ℝ)) + 3 * (k : ℝ) ^ 2) ^ 2 * ((k : ℝ) + 1) =
          8 * ((k : ℝ) + 1) * (n : ℝ) + 12 * Real.sqrt (2 * (n : ℝ)) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) +
            9 * (k : ℝ) ^ 4 * ((k : ℝ) + 1) := by
        calc _ = (4 * (Real.sqrt (2 * (n : ℝ))) ^ 2 + 12 * Real.sqrt (2 * (n : ℝ)) * (k : ℝ) ^ 2 +
              9 * (k : ℝ) ^ 4) * ((k : ℝ) + 1) := by ring
          _ = (4 * (2 * (n : ℝ)) + 12 * Real.sqrt (2 * (n : ℝ)) * (k : ℝ) ^ 2 +
              9 * (k : ℝ) ^ 4) * ((k : ℝ) + 1) := by rw [hsq2]
          _ = _ := by ring
      rw [hexp]
      have hnn1 : (0 : ℝ) ≤ 9 * (k : ℝ) ^ 4 * ((k : ℝ) + 1) := by positivity
      have hnn2 : (0 : ℝ) ≤ 6 * Real.sqrt (2 * (n : ℝ)) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) := by positivity
      linarith
    have hsq_final : ((2 * p * Nat.sqrt (n / me) : ℝ)) ^ 2 ≤
        (2 * Real.sqrt (2 * (n : ℝ)) + 3 * (k : ℝ) ^ 2) ^ 2 :=
      le_of_mul_le_mul_right (hprodR.trans hquad) (by positivity)
    have hle_abs := Real.sqrt_le_sqrt hsq_final
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle_abs
    exact hle_abs
  have h2pq : 2 * p * q = 2 * p * Nat.sqrt (n / me) + 2 * p := by
    change 2 * p * (Nat.sqrt (n / me) + 1) = _; ring
  have h6p : 6 * p * Nat.sqrt q ≤ 9 * p * k := by
    have : 6 * p * Nat.sqrt q = 3 * p * (2 * Nat.sqrt q) := by ring
    nlinarith
  have htail : 9 * p * k + 7 * p ≤ 48 * k ^ 2 := by
    rw [hp_eq]; nlinarith
  have hme_ubR : ((meA n).card : ℝ) ≤ 2 * (n : ℝ) + (2 * p * Nat.sqrt (n / me) : ℝ) +
      ((9 * p * k + 7 * p : ℕ) : ℝ) := by
    have hnat : (meA n).card ≤ 2 * n + 2 * p * Nat.sqrt (n / me) + (9 * p * k + 7 * p) := by omega
    exact_mod_cast hnat
  have htailR : ((9 * p * k + 7 * p : ℕ) : ℝ) ≤ 48 * (k : ℝ) ^ 2 := by exact_mod_cast htail
  linarith

end TwoCnfAmo
