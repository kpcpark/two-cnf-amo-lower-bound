import TwoCnfAmo.Model
import Mathlib.Data.Nat.Sqrt

/-!
# TwoCnfAmo.Reduction — Regular-Form Reduction, DAG Acyclicity, Davis–Putnam Bound, and Source-Degree Recurrence

Formalizes Steps 2–5 of the 2-CNF `AtMostOne` lower-bound induction:
1. Literal substitution (`substLit`, `pullbackAssign`, `substFormula`) with unconditional
   semantic pullback `evalLit_pullbackAssign`.
2. Step 2: Single-clause collapse (`single_clause_collapse`, Lemma 2a), unified input deletion
   (`delete_input_var`), high-degree deletion (Lemma 2b), and direct input-input elimination
   (Lemma 2c, via direct `Sym2` partner uniqueness).
3. Step 3: Acyclicity of `D(ψ)` (`psi_acyclic`, Lemma 3a) and Davis–Putnam degree bound
   `2 ≤ litDeg φ l` (`davis_putnam_degree`, Lemma 3b).
4. Steps 4–5: Semantic source deletion & disjoint-incidence source-degree bound (`P2_step_recurrence`).
-/

namespace TwoCnfAmo

open Finset

/-! ### 1. Literal Degree & Unconditional Semantic Substitution -/

def litDeg (φ : Formula2) (l : Lit) : ℕ := (φ.filter (fun c => l ∈ c)).card

def substLit (src dst l : Lit) : Lit :=
  if l = src then dst else if l = negLit src then negLit dst else l

theorem substLit_neg (src dst l : Lit) :
    substLit src dst (negLit l) = negLit (substLit src dst l) := by
  rcases l with ⟨vl, bl⟩; rcases src with ⟨vs, bs⟩
  by_cases hv : vl = vs
  · subst hv; cases bl <;> cases bs <;> simp [substLit, negLit]
  · unfold substLit
    have h1 : (vl, !bl) ≠ (vs, bs) := fun h => hv (congrArg Prod.fst h)
    have h2 : (vl, !bl) ≠ (vs, !bs) := fun h => hv (congrArg Prod.fst h)
    have h3 : (vl, bl) ≠ (vs, bs) := fun h => hv (congrArg Prod.fst h)
    have h4 : (vl, bl) ≠ (vs, !bs) := fun h => hv (congrArg Prod.fst h)
    simp [negLit, h1, h2, h3, h4]

def pullbackAssign (src dst : Lit) (σ : Var → Bool) : Var → Bool :=
  Function.update σ src.1 (if src.2 == dst.2 then σ dst.1 else !(σ dst.1))

theorem evalLit_pullbackAssign (src dst : Lit) (σ : Var → Bool) (l : Lit) :
    evalLit (pullbackAssign src dst σ) l = evalLit σ (substLit src dst l) := by
  unfold substLit
  split_ifs with h1 h2
  · rw [h1]; rcases src with ⟨vs, bs⟩; rcases dst with ⟨vd, bd⟩
    simp only [pullbackAssign, evalLit, Function.update_self]
    cases bs <;> cases bd <;> cases σ vd <;> rfl
  · rw [h2, evalLit_neg, evalLit_neg]
    rcases src with ⟨vs, bs⟩; rcases dst with ⟨vd, bd⟩
    simp only [pullbackAssign, evalLit, Function.update_self]
    cases bs <;> cases bd <;> cases σ vd <;> rfl
  · have hne : l.1 ≠ src.1 := fun hv => by
      rcases l with ⟨vl, bl⟩; rcases src with ⟨vs, bs⟩
      simp only at hv; subst hv; cases bl <;> cases bs <;> simp_all
    simp only [evalLit, pullbackAssign, Function.update_of_ne hne]

theorem pullbackAssign_eq_self {src dst : Lit} {σ : Var → Bool}
    (h : evalLit σ src = evalLit σ dst) : pullbackAssign src dst σ = σ := by
  funext v
  by_cases hv : v = src.1
  · subst hv; rcases src with ⟨vs, bs⟩; rcases dst with ⟨vd, bd⟩
    simp only [pullbackAssign, Function.update_self]
    simp only [evalLit] at h
    cases bs <;> cases bd <;> cases h1 : σ vs <;> cases h2 : σ vd <;> simp_all
  · exact Function.update_of_ne hv _ _

def substClause (src dst : Lit) (c : Clause2) : Clause2 := c.map (substLit src dst)

theorem satClause2_substClause (src dst : Lit) (σ : Var → Bool) (c : Clause2) :
    SatClause2 σ (substClause src dst c) ↔ SatClause2 (pullbackAssign src dst σ) c := by
  induction c using Sym2.ind with
  | _ a b =>
    change SatClause2 σ s(substLit src dst a, substLit src dst b) ↔ _
    simp only [satClause2_mk, evalLit_pullbackAssign]

def isTautClause (c : Clause2) : Bool :=
  c.lift ⟨fun a b => decide (a = negLit b), fun a b => by
    dsimp; rcases a with ⟨va, ba⟩; rcases b with ⟨vb, bb⟩
    cases ba <;> cases bb <;> simp [eq_comm]⟩

theorem isTautClause_eq_true {c : Clause2} :
    isTautClause c = true ↔ ∃ l, c = s(l, negLit l) := by
  induction c using Sym2.ind with
  | _ a b =>
    simp only [isTautClause, Sym2.lift_mk, decide_eq_true_eq]
    constructor
    · intro h; refine ⟨b, ?_⟩; rw [h, Sym2.eq_swap]
    · rintro ⟨l, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

def substFormula (src dst : Lit) (φ : Formula2) : Formula2 :=
  (φ.image (substClause src dst)).filter (fun c => !isTautClause c)

theorem sat2_substFormula (src dst : Lit) (σ : Var → Bool) (φ : Formula2) :
    Sat2 σ (substFormula src dst φ) ↔ Sat2 (pullbackAssign src dst σ) φ := by
  constructor
  · intro h c hc
    rw [← satClause2_substClause]
    cases ht : isTautClause (substClause src dst c)
    · exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hc, by simp [ht]⟩)
    · rcases isTautClause_eq_true.mp ht with ⟨l, hl⟩
      rw [hl, satClause2_mk]
      cases hv : evalLit σ l
      · exact Or.inr (by rw [evalLit_neg, hv]; rfl)
      · exact Or.inl rfl
  · intro h c' hc'
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hc').1 with ⟨c, hc, rfl⟩
    exact (satClause2_substClause src dst σ c).mpr (h c hc)

theorem substFormula_card_le (src dst : Lit) (φ : Formula2) :
    (substFormula src dst φ).card ≤ φ.card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp))]
  congr 1; ext x; simp only [mem_union, mem_filter]; tauto

/-! ### 2. Step 2: Single-Clause Collapse, Input Deletion, & Direct-Clause Elimination -/

theorem sym2_eq_of_mem_mem {a b : Lit} (hab : a ≠ b) {c : Clause2} (ha : a ∈ c) (hb : b ∈ c) :
    c = s(a, b) := by
  induction c using Sym2.ind with
  | _ u v =>
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

theorem no_pos_input_litDeg_pos {X : Finset Var} {θ : Formula2}
    (hgen : IsGenPEnc2 X θ) (hn : 2 ≤ X.card)
    (hNoPos : ∀ c ∈ θ, ∀ z ∈ X, (z, true) ∉ c) {x : Var} (hx : x ∈ X) :
    1 ≤ litDeg θ (x, false) := by
  by_contra h0
  have hnoNeg : ∀ c ∈ θ, (x, false) ∉ c := fun c hc hmem => by
    have hpos : 0 < litDeg θ (x, false) :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter (p := fun c => (x, false) ∈ c) |>.mpr ⟨hc, hmem⟩⟩
    omega
  rcases Finset.exists_mem_ne (by omega : 1 < X.card) x with ⟨y, hyX, hyx⟩
  rcases hgen.1 y hyX with ⟨σ, hσ, hyT⟩
  let σ' := Function.update σ x true
  have hSat' : Sat2 σ' θ := fun c hc => by
    rcases hσ c hc with ⟨u, hu, huT⟩
    have hux : u.1 ≠ x := fun hux => by
      rcases u with ⟨v, b⟩; simp only at hux; subst hux
      cases b; exact hnoNeg c hc hu; exact hNoPos c hc v hx hu
    exact ⟨u, hu, by rw [evalLit_eq_true]; simp only [σ', Function.update_of_ne hux]; exact evalLit_eq_true.mp huT⟩
  have hdisj := hgen.2 x hx y hyX hyx.symm σ' hSat'
  simp [σ', hyx, hyT] at hdisj

theorem single_clause_collapse {X : Finset Var} {θ : Formula2}
    (hgen : IsGenPEnc2 X θ) (hn : 3 ≤ X.card)
    (hNoPos : ∀ c ∈ θ, ∀ z ∈ X, (z, true) ∉ c) {x : Var} (hx : x ∈ X)
    (hdeg1 : litDeg θ (x, false) = 1) :
    ∃ θ' : Formula2, IsGenPEnc2 X θ' ∧ θ'.card < θ.card := by
  classical
  rcases Finset.card_eq_one.mp hdeg1 with ⟨c0, hc0eq⟩
  have hc0mem : c0 ∈ θ.filter (fun c => (x, false) ∈ c) := hc0eq.symm ▸ Finset.mem_singleton_self c0
  have hc0 : c0 ∈ θ := (Finset.mem_filter.mp hc0mem).1
  have hx0 : (x, false) ∈ c0 := (Finset.mem_filter.mp hc0mem).2
  have huniq : ∀ c ∈ θ, (x, false) ∈ c → c = c0 := fun c hc hxc =>
    Finset.mem_singleton.mp (hc0eq ▸ Finset.mem_filter.mpr ⟨hc, hxc⟩)
  let w : Lit := hx0.other
  have hc0s : s((x, false), w) = c0 := Sym2.other_spec hx0
  have hw_ne_negx : w ≠ (x, false) := fun heq => by
    rcases hgen.1 x hx with ⟨σ, hσ, hxT⟩
    have hs := (satClause2_mk).mp (hc0s.symm ▸ hσ c0 hc0)
    rw [heq] at hs; simp [hxT] at hs
  have hwX : w.1 ∉ X := fun hwmem => by
    cases hwb : w.2
    · have hwx : w.1 ≠ x := fun heq => hw_ne_negx (Prod.ext heq hwb)
      have hcard2 : 1 ≤ ((X.erase x).erase w.1).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwx, hwmem⟩),
            Finset.card_erase_of_mem hx]; omega
      rcases Finset.card_pos.mp (by omega : 0 < ((X.erase x).erase w.1).card) with ⟨z, hz⟩
      have hzw : z ≠ w.1 := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have hzX : z ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      rcases hgen.1 z hzX with ⟨σ, hσ, hzT⟩
      have hwF : σ w.1 = false := (hgen.2 z hzX w.1 hwmem hzw σ hσ).resolve_left (by simp [hzT])
      let σ' := Function.update σ x true
      have hSat' : Sat2 σ' θ := fun c hc => by
        by_cases hce : c = c0
        · subst hce; rw [← hc0s, satClause2_mk]; right
          rw [evalLit_eq_true]; simp only [σ', Function.update_of_ne hwx, hwF, hwb]
        · rcases hσ c hc with ⟨u, hu, huT⟩
          have hux : u.1 ≠ x := fun hux => by
            rcases u with ⟨v, b⟩; simp only at hux; subst hux
            cases b; exact hce (huniq c hc hu); exact hNoPos c hc v hx hu
          exact ⟨u, hu, by rw [evalLit_eq_true]; simp only [σ', Function.update_of_ne hux]; exact evalLit_eq_true.mp huT⟩
      have hdisj := hgen.2 x hx z hzX hzx.symm σ' hSat'
      simp [σ', hzx, hzT] at hdisj
    · exact hNoPos c0 hc0 w.1 hwmem (by rw [← hwb]; exact Sym2.other_mem hx0)
  let θ1 : Formula2 := θ.erase c0
  let θ' : Formula2 := substFormula w (x, true) θ1
  have hlt : θ'.card < θ.card := (substFormula_card_le _ _ _).trans_lt (Finset.card_erase_lt_of_mem hc0)
  have hno_x_θ1 : ∀ c ∈ θ1, ∀ l ∈ c, l.1 ≠ x := fun c hc l hl hlv => by
    rcases l with ⟨v, b⟩; simp only at hlv; subst hlv
    cases b
    · exact (Finset.mem_erase.mp hc).1 (huniq c (Finset.mem_of_mem_erase hc) hl)
    · exact hNoPos c (Finset.mem_of_mem_erase hc) v hx hl
  refine ⟨θ', ⟨fun y hy => ?_, fun a ha b hb hab σ hσ => ?_⟩, hlt⟩
  · rcases hgen.1 y hy with ⟨σ, hσ, hyT⟩
    by_cases hyx : y = x
    · subst hyx
      have hwT : evalLit σ w = true := by
        have hs := (satClause2_mk).mp (hc0s.symm ▸ hσ c0 hc0)
        rw [evalLit_neg_var, hyT] at hs; exact hs.resolve_left (by decide)
      exact ⟨σ, (sat2_substFormula _ _ _ _).mpr (by
        rw [pullbackAssign_eq_self (by rw [hwT, evalLit_pos, hyT])]; exact fun c hc => hσ c (Finset.mem_of_mem_erase hc)), hyT⟩
    · let σ' := Function.update σ x (evalLit σ w)
      have hSat' : Sat2 σ' θ' := (sat2_substFormula _ _ _ _).mpr (fun c hc => by
        rcases hσ c (Finset.mem_of_mem_erase hc) with ⟨u, hu, huT⟩
        have hux : u.1 ≠ x := hno_x_θ1 c hc u hu
        refine ⟨u, hu, ?_⟩
        by_cases huw : u.1 = w.1
        · have heq_w : evalLit (pullbackAssign w (x, true) σ') w = evalLit σ w := by
            rw [evalLit_pullbackAssign]; simp [substLit, σ']
          rcases u with ⟨vu, bu⟩; rcases w with ⟨vw, bw⟩; simp only at huw; subst huw
          by_cases hbb : bu = bw
          · subst hbb; rw [heq_w]; exact huT
          · have hneg : (vu, bu) = negLit (vu, bw) := by
              simp [negLit]; revert hbb; cases bu <;> cases bw <;> decide
            rw [hneg, evalLit_neg, heq_w, ← evalLit_neg, ← hneg]; exact huT
        · rw [evalLit_eq_true]; simp only [pullbackAssign, Function.update_of_ne huw, σ', Function.update_of_ne hux]
          exact evalLit_eq_true.mp huT)
      exact ⟨σ', hSat', by simp [σ', hyx, hyT]⟩
  · have hSat1 : Sat2 (pullbackAssign w (x, true) σ) θ1 := (sat2_substFormula _ _ _ _).mp hσ
    have hSatθ : Sat2 (pullbackAssign w (x, true) σ) θ := fun c hc => by
      by_cases hce : c = c0
      · subst hce; rw [← hc0s, satClause2_mk]
        have hxw : x ≠ w.1 := fun h => hwX (h ▸ hx)
        rw [evalLit_pullbackAssign w (x, true) σ w, show substLit w (x, true) w = (x, true) by simp [substLit]]
        rw [evalLit_neg_var, evalLit_pos, pullbackAssign, Function.update_of_ne hxw]
        cases σ x <;> simp
      · exact hSat1 c (Finset.mem_erase.mpr ⟨hce, hc⟩)
    have hres := hgen.2 a ha b hb hab _ hSatθ
    have haw : a ≠ w.1 := fun h => hwX (h ▸ ha)
    have hbw : b ≠ w.1 := fun h => hwX (h ▸ hb)
    simpa [pullbackAssign, Function.update_of_ne haw, Function.update_of_ne hbw] using hres

theorem delete_input_var {X : Finset Var} {θ : Formula2}
    (hgen : IsGenPEnc2 X θ) (hNoPos : ∀ c ∈ θ, ∀ z ∈ X, (z, true) ∉ c) {x : Var} (hx : x ∈ X) :
    let θ' := θ.filter (fun c => (x, false) ∉ c)
    IsGenPEnc2 (X.erase x) θ' ∧
    (∀ c ∈ θ', ∀ z ∈ X.erase x, (z, true) ∉ c) ∧
    θ'.card + litDeg θ (x, false) = θ.card := by
  intro θ'
  have hsub : θ' ⊆ θ := Finset.filter_subset _ _
  refine ⟨⟨fun y hy => let ⟨σ, hσ, hyT⟩ := hgen.1 y (Finset.mem_of_mem_erase hy);
    ⟨σ, fun c hc => hσ c (hsub hc), hyT⟩, fun a ha b hb hab σ hσ => ?_⟩,
    fun c hc z hz => hNoPos c (hsub hc) z (Finset.mem_of_mem_erase hz), ?_⟩
  · let σ' := Function.update σ x false
    have hSat' : Sat2 σ' θ := fun c hc => by
      by_cases hxc : (x, false) ∈ c
      · exact ⟨(x, false), hxc, by simp [σ']⟩
      · rcases hσ c (Finset.mem_filter.mpr ⟨hc, hxc⟩) with ⟨u, hu, huT⟩
        have hux : u.1 ≠ x := fun hux => by
          rcases u with ⟨v, b⟩; simp only at hux; subst hux
          cases b; exact hxc hu; exact hNoPos c hc v hx hu
        exact ⟨u, hu, by rw [evalLit_eq_true]; simp only [σ', Function.update_of_ne hux]; exact evalLit_eq_true.mp huT⟩
    have hres := hgen.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab σ' hSat'
    simpa [σ', Function.update_of_ne (Finset.mem_erase.mp ha).1,
      Function.update_of_ne (Finset.mem_erase.mp hb).1] using hres
  · rw [add_comm]; exact card_filter_add_not θ (fun c => (x, false) ∈ c)

theorem direct_input_clause_reduction {n : ℕ} {X : Finset Var} {φ : Formula2}
    (hX : X.card = n) (hn : 4 ≤ n) (hmin : IsMinimal2 X φ)
    (hdeg2 : ∀ z ∈ X, litDeg φ (z, false) = 2)
    {x y : Var} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (hmem : s((x, false), (y, false)) ∈ φ) : P2 (n - 1) + 3 ≤ φ.card := by
  have hdel := delete_input_var hmin.1 (minimal_no_pos_input hmin (by omega)) hx
  set φ1 := φ.filter (fun c => (x, false) ∉ c)
  have hX1 : (X.erase x).card = n - 1 := by rw [Finset.card_erase_of_mem hx, hX]
  have hy1 : y ∈ X.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hdeg1_y : litDeg φ1 (y, false) = 1 := by
    have hsplit : ((φ.filter (fun c => (y, false) ∈ c)).filter (fun c => (x, false) ∈ c)).card +
        ((φ.filter (fun c => (y, false) ∈ c)).filter (fun c => (x, false) ∉ c)).card =
        litDeg φ (y, false) := card_filter_add_not _ _
    have hboth : (φ.filter (fun c => (y, false) ∈ c)).filter (fun c => (x, false) ∈ c) =
        {s((x, false), (y, false))} := by
      ext c; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨⟨_, hyc⟩, hxc⟩ => sym2_eq_of_mem_mem (by simp [hxy]) hxc hyc,
        fun h => h ▸ ⟨⟨hmem, by simp⟩, by simp⟩⟩
    have hrem : (φ.filter (fun c => (y, false) ∈ c)).filter (fun c => (x, false) ∉ c) =
        φ1.filter (fun c => (y, false) ∈ c) := by ext c; simp only [φ1, mem_filter]; tauto
    rw [hboth, Finset.card_singleton, hrem, hdeg2 y hy] at hsplit
    change 1 + litDeg φ1 (y, false) = 2 at hsplit; omega
  rcases single_clause_collapse hdel.1 (by omega) hdel.2.1 hy1 hdeg1_y with ⟨φ2, hgen2, hlt2⟩
  have hle : P2 (n - 1) ≤ φ2.card := P2_le hX1 hgen2
  have hcard1 : φ1.card + 2 = φ.card := by simpa [hdeg2 x hx] using hdel.2.2
  omega

/-! ### 3. Step 3: Acyclicity of `D(ψ)` & Davis–Putnam Degree Lower Bound -/

def psiAux (X : Finset Var) (φ : Formula2) : Formula2 :=
  φ.filter (fun c => ∀ x ∈ X, (x, false) ∉ c)

theorem reach2_mono {φ1 φ2 : Formula2} (h : φ1 ⊆ φ2) {a b : Lit} (hr : Reach2 φ1 a b) :
    Reach2 φ2 a b := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (h hs)

theorem psi_acyclic {X : Finset Var} {φ : Formula2} (hmin : IsMinimal2 X φ) (hn : 2 ≤ X.card) :
    ∀ l : Lit, ¬ TReach2 (psiAux X φ) l l := by
  intro l hcyc
  have hNoPos := minimal_no_pos_input hmin hn
  have hsub : psiAux X φ ⊆ φ := Finset.filter_subset _ _
  cases hcyc with
  | single he =>
    exact minimal_no_taut hmin (negLit l) (by simpa [Edge2] using hsub he)
  | tail htr he =>
    rename_i w
    by_cases hwl : w = l
    · subst w; exact minimal_no_taut hmin (negLit l) (by simpa [Edge2] using hsub he)
    · have heφ : s(negLit w, l) ∈ φ := hsub he
      have hwX : w.1 ∉ X := fun hwmem => by
        cases hwb : w.2
        · exact hNoPos _ heφ w.1 hwmem (by simp [negLit, hwb])
        · exact (Finset.mem_filter.mp he).2 w.1 hwmem (by simp [negLit, hwb])
      have hr1 : Reach2 φ l w := reach2_mono hsub htr.to_reflTransGen
      have hr2 : Reach2 φ w l := Relation.ReflTransGen.single heφ
      have hne_neg : w ≠ negLit l := fun h => minimal_no_reach_neg hmin hn l (h ▸ hr1)
      have hvar_ne : w.1 ≠ l.1 := fun hv => by
        rcases w with ⟨vw, bw⟩; rcases l with ⟨vl, bl⟩; simp only at hv; subst hv
        cases bw <;> cases bl <;> simp_all
      let φ' := substFormula w l φ
      have hlt : φ'.card < φ.card := by
        have hsub' : φ' ⊆ (φ.erase s(negLit w, l)).image (substClause w l) := by
          intro c' hc'
          rcases Finset.mem_filter.mp hc' with ⟨him, hnt⟩
          rcases Finset.mem_image.mp him with ⟨c, hc, rfl⟩
          refine Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, rfl⟩
          rintro rfl
          have h1 : substLit w l (negLit w) = negLit l := by
            unfold substLit; split_ifs with h0 h0'
            · exact absurd h0 (negLit_ne_self w)
            · rfl
            · exact absurd rfl h0'
          have h2 : substLit w l l = l := by
            unfold substLit
            have hn1 : l ≠ w := fun h => hvar_ne (by simpa using congrArg Prod.fst h.symm)
            have hn2 : l ≠ negLit w := fun h => hvar_ne (by simpa using congrArg Prod.fst h.symm)
            split_ifs <;> simp_all
          have htaut : isTautClause (substClause w l s(negLit w, l)) = true := by
            rw [isTautClause_eq_true]
            refine ⟨negLit l, ?_⟩
            change s(substLit w l (negLit w), substLit w l l) = s(negLit l, negLit (negLit l))
            rw [h1, h2, negLit_negLit]
          rw [htaut] at hnt; simp at hnt
        exact (Finset.card_le_card hsub').trans_lt
          (Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem heφ))
      have hgen' : IsGenPEnc2 X φ' := ⟨fun x hx => by
        rcases hmin.1.1 x hx with ⟨σ, hσ, hxT⟩
        have heq : evalLit σ w = evalLit σ l := by
          cases h1 : evalLit σ w <;> cases h2 : evalLit σ l
          · rfl
          · have := reach2_sound hr1 hσ h2; simp [h1] at this
          · have := reach2_sound hr2 hσ h1; simp [h2] at this
          · rfl
        exact ⟨σ, (sat2_substFormula w l σ φ).mpr (by rw [pullbackAssign_eq_self heq]; exact hσ), hxT⟩,
        fun a ha b hb hab σ hσ => by
          have hres := hmin.1.2 a ha b hb hab _ ((sat2_substFormula w l σ φ).mp hσ)
          have haw : a ≠ w.1 := fun h => hwX (h ▸ ha)
          have hbw : b ≠ w.1 := fun h => hwX (h ▸ hb)
          simpa [pullbackAssign, Function.update_of_ne haw, Function.update_of_ne hbw] using hres⟩
      exact absurd (hmin.2 φ' hgen') (by omega)

theorem davis_putnam_degree {X : Finset Var} {φ : Formula2} (hmin : IsMinimal2 X φ)
    (hn : 2 ≤ X.card) {l : Lit} (hlV : l.1 ∈ vars2 φ) (hlX : l.1 ∉ X) :
    2 ≤ litDeg φ l := by
  classical
  by_contra hlt2
  let P := φ.filter (fun c => l ∈ c)
  let Q := φ.filter (fun c => negLit l ∈ c)
  let R := φ.filter (fun c => l ∉ c ∧ negLit l ∉ c)
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun c h1 h2 =>
    minimal_no_taut hmin l (sym2_eq_of_mem_mem (negLit_ne_self l).symm
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 ▸ (Finset.mem_filter.mp h1).1)
  have hPR : Disjoint P R := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hQR : Disjoint Q R := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hunion : P ∪ Q ∪ R = φ := by ext c; simp only [P, Q, R, mem_union, mem_filter]; tauto
  have hsum : P.card + Q.card + R.card = φ.card := by
    rw [← Finset.card_union_of_disjoint hPQ,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPR, hQR⟩), hunion]
  have hPQ_pos : 0 < P.card + Q.card := by
    rcases mem_vars2.mp hlV with ⟨c, hc, u, hu, huv⟩
    have hcases : u = l ∨ u = negLit l := by
      rcases u with ⟨vu, bu⟩; rcases l with ⟨vl, bl⟩; simp only at huv; subst huv
      cases bu <;> cases bl <;> simp
    rcases hcases with rfl | rfl
    · exact Nat.add_pos_left (Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hu⟩⟩) _
    · exact Nat.add_pos_right _ (Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hu⟩⟩)
  have hno_l_R : ∀ c ∈ R, ∀ u ∈ c, u.1 ≠ l.1 := fun c hc u hu huv => by
    rcases u with ⟨vu, bu⟩; rcases l with ⟨vl, bl⟩; simp only at huv; subst huv
    have h1 := (Finset.mem_filter.mp hc).2.1; have h2 := (Finset.mem_filter.mp hc).2.2
    cases bu <;> cases bl <;> simp_all
  have hP01 : P.card = 0 ∨ P.card = 1 := by
    have hPlit : P.card = litDeg φ l := rfl
    omega
  rcases hP01 with hP0 | hP1
  · have hPempty : P = ∅ := Finset.card_eq_zero.mp hP0
    have hgenR : IsGenPEnc2 X R := ⟨fun x hx => let ⟨σ, hσ, hxT⟩ := hmin.1.1 x hx;
      ⟨σ, fun c hc => hσ c (Finset.mem_filter.mp hc).1, hxT⟩, fun a ha b hb hab σ hσ => by
        let σ' := Function.update σ l.1 (!l.2)
        have hSat' : Sat2 σ' φ := fun c hc => by
          have hmem : c ∈ P ∪ Q ∪ R := hunion.symm ▸ hc
          simp only [hPempty, Finset.empty_union, mem_union] at hmem
          rcases hmem with hcQ | hcR
          · exact ⟨negLit l, (Finset.mem_filter.mp hcQ).2, by simp [σ']⟩
          · rcases hσ c hcR with ⟨u, hu, huT⟩
            exact ⟨u, hu, by rw [evalLit_eq_true]; simp only [σ', Function.update_of_ne (hno_l_R c hcR u hu)]; exact evalLit_eq_true.mp huT⟩
        have hres := hmin.1.2 a ha b hb hab σ' hSat'
        have hal : a ≠ l.1 := fun h => hlX (h ▸ ha)
        have hbl : b ≠ l.1 := fun h => hlX (h ▸ hb)
        simpa [σ', Function.update_of_ne hal, Function.update_of_ne hbl] using hres⟩
    exact absurd (hmin.2 R hgenR) (by omega)
  · rcases Finset.card_eq_one.mp hP1 with ⟨c0, hc0eq⟩
    have hc0P : c0 ∈ P := hc0eq.symm ▸ Finset.mem_singleton_self c0
    have hc0φ : c0 ∈ φ := (Finset.mem_filter.mp hc0P).1
    have hl0 : l ∈ c0 := (Finset.mem_filter.mp hc0P).2
    let u : Lit := hl0.other
    have hc0s : s(l, u) = c0 := Sym2.other_spec hl0
    have hu_var : u.1 ≠ l.1 := fun hv => by
      have hluφ : s(l, u) ∈ φ := hc0s ▸ hc0φ
      rcases u with ⟨vu, bu⟩; rcases l with ⟨vl, bl⟩; simp only at hv; subst hv
      cases bu <;> cases bl
      · exact minimal_no_unit hmin hn (vu, false) hluφ
      · exact minimal_no_taut hmin (vu, true) hluφ
      · exact minimal_no_taut hmin (vu, false) hluφ
      · exact minimal_no_unit hmin hn (vu, true) hluφ
    let φ' : Formula2 := R ∪ Q.image (fun (c : Clause2) => if h : negLit l ∈ c then s(u, h.other) else c)
    have hlt' : φ'.card < φ.card :=
      (Finset.card_union_le _ _).trans_lt ((Nat.add_le_add_left Finset.card_image_le _).trans_lt (by omega))
    have hgen' : IsGenPEnc2 X φ' := ⟨fun x hx => by
      rcases hmin.1.1 x hx with ⟨σ, hσ, hxT⟩
      refine ⟨σ, fun c' hc' => ?_, hxT⟩
      rcases Finset.mem_union.mp hc' with hcR | hcQ
      · exact hσ c' (Finset.mem_filter.mp hcR).1
      · rcases Finset.mem_image.mp hcQ with ⟨c, hc, rfl⟩
        have hnl : negLit l ∈ c := (Finset.mem_filter.mp hc).2
        split_ifs; rw [satClause2_mk]
        have hs0 := (satClause2_mk).mp (hc0s.symm ▸ hσ c0 hc0φ)
        have hsc := (satClause2_mk).mp ((Sym2.other_spec hnl).symm ▸ hσ c (Finset.mem_filter.mp hc).1)
        cases hlv : evalLit σ l
        · rw [hlv] at hs0; exact Or.inl (hs0.resolve_left (by decide))
        · rw [evalLit_neg, hlv] at hsc; exact Or.inr (hsc.resolve_left (by decide))
      , fun a ha b hb hab σ hσ => by
        have hSat' : ∃ σ' : Var → Bool, (∀ v, v ≠ l.1 → σ' v = σ v) ∧ Sat2 σ' φ := by
          by_cases huT : evalLit σ u = true
          · refine ⟨Function.update σ l.1 (!l.2), fun v hv => Function.update_of_ne hv _ _, fun c hc => ?_⟩
            rcases Finset.mem_union.mp (hunion.symm ▸ hc) with hPQm | hcR
            · rcases Finset.mem_union.mp hPQm with hcP | hcQ
              · have hce : c = c0 := Finset.mem_singleton.mp (hc0eq ▸ hcP)
                subst hce; rw [← hc0s, satClause2_mk]; right
                rw [evalLit_eq_true]; simp only [Function.update_of_ne hu_var]; exact evalLit_eq_true.mp huT
              · exact ⟨negLit l, (Finset.mem_filter.mp hcQ).2, by simp⟩
            · rcases hσ c (Finset.mem_union_left _ hcR) with ⟨w, hw, hwT⟩
              exact ⟨w, hw, by rw [evalLit_eq_true]; simp only [Function.update_of_ne (hno_l_R c hcR w hw)]; exact evalLit_eq_true.mp hwT⟩
          · refine ⟨Function.update σ l.1 l.2, fun v hv => Function.update_of_ne hv _ _, fun c hc => ?_⟩
            rcases Finset.mem_union.mp (hunion.symm ▸ hc) with hPQm | hcR
            · rcases Finset.mem_union.mp hPQm with hcP | hcQ
              · exact ⟨l, (Finset.mem_filter.mp hcP).2, by simp⟩
              · have hnl : negLit l ∈ c := (Finset.mem_filter.mp hcQ).2
                have hm' : s(u, hnl.other) ∈ φ' :=
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hcQ, by split_ifs; rfl⟩)
                have hoT : evalLit σ hnl.other = true :=
                  ((satClause2_mk).mp (hσ _ hm')).resolve_left huT
                have ho_var : hnl.other.1 ≠ l.1 := fun hv => by
                  have hspec : s(negLit l, hnl.other) ∈ φ := (Sym2.other_spec hnl).symm ▸ hc
                  rcases ho : hnl.other with ⟨vo, bo⟩; rcases l with ⟨vl, bl⟩
                  simp only [ho] at hv hspec; subst hv
                  cases bo <;> cases bl
                  · exact minimal_no_taut hmin (vo, true) hspec
                  · exact minimal_no_unit hmin hn (vo, false) hspec
                  · exact minimal_no_unit hmin hn (vo, true) hspec
                  · exact minimal_no_taut hmin (vo, false) hspec
                exact ⟨hnl.other, Sym2.other_mem hnl, by
                  rw [evalLit_eq_true]; simp only [Function.update_of_ne ho_var]; exact evalLit_eq_true.mp hoT⟩
            · rcases hσ c (Finset.mem_union_left _ hcR) with ⟨w, hw, hwT⟩
              exact ⟨w, hw, by rw [evalLit_eq_true]; simp only [Function.update_of_ne (hno_l_R c hcR w hw)]; exact evalLit_eq_true.mp hwT⟩
        rcases hSat' with ⟨σ', hEq, hSatφ⟩
        have hres := hmin.1.2 a ha b hb hab σ' hSatφ
        have hal : a ≠ l.1 := fun h => hlX (h ▸ ha)
        have hbl : b ≠ l.1 := fun h => hlX (h ▸ hb)
        simpa [hEq a hal, hEq b hbl] using hres⟩
    exact absurd (hmin.2 φ' hgen') (by omega)

/-! ### 4. Steps 4 & 5: Semantic Source Deletion & Disjoint-Incidence Bound -/

theorem exists_source_reach {X : Finset Var} {φ : Formula2} (hmin : IsMinimal2 X φ) (hn : 2 ≤ X.card) :
    let ψ := psiAux X φ
    let LitY : Finset Lit := (vars2 φ \ X).biUnion (fun y => {(y, true), (y, false)})
    let S := LitY.filter (fun l => litDeg ψ l = 0)
    ∀ w ∈ LitY, ∃ s ∈ S, Reach2 ψ s w := by
  classical
  intro ψ LitY S
  have hNoPos := minimal_no_pos_input hmin hn
  have hsub : ψ ⊆ φ := Finset.filter_subset _ _
  have hmemY : ∀ {a b}, Edge2 ψ a b → a ∈ LitY := by
    intro a b he
    have haV : a.1 ∈ vars2 φ := mem_vars2.mpr ⟨s(negLit a, b), hsub he, negLit a, by simp, by simp⟩
    have haX : a.1 ∉ X := fun hax => by
      cases hab : a.2
      · exact hNoPos _ (hsub he) a.1 hax (by simp [negLit, hab])
      · exact (Finset.mem_filter.mp he).2 a.1 hax (by simp [negLit, hab])
    refine Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_sdiff.mpr ⟨haV, haX⟩, ?_⟩
    rcases a with ⟨v, b⟩; cases b <;> simp
  have hind : ∀ k (w : Lit), w ∈ LitY → (LitY.filter (fun z => TReach2 ψ z w)).card ≤ k →
      ∃ s ∈ S, Reach2 ψ s w := by
    intro k
    induction k with
    | zero =>
      intro w hw h0
      refine ⟨w, Finset.mem_filter.mpr ⟨hw, ?_⟩, Relation.ReflTransGen.refl⟩
      by_contra hne0
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne0) with ⟨c, hc⟩
      have hcw : w ∈ c := (Finset.mem_filter.mp hc).2
      have hcψ : c ∈ ψ := (Finset.mem_filter.mp hc).1
      let u := negLit hcw.other
      have he : Edge2 ψ u w := by
        show s(negLit (negLit hcw.other), w) ∈ ψ
        rw [negLit_negLit, Sym2.eq_swap, Sym2.other_spec hcw]; exact hcψ
      have huin : u ∈ LitY.filter (fun z => TReach2 ψ z w) :=
        Finset.mem_filter.mpr ⟨hmemY he, Relation.TransGen.single he⟩
      have := Finset.card_pos.mpr ⟨u, huin⟩; omega
    | succ k ih =>
      intro w hw hk
      by_cases hwS : litDeg ψ w = 0
      · exact ⟨w, Finset.mem_filter.mpr ⟨hw, hwS⟩, Relation.ReflTransGen.refl⟩
      · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hwS) with ⟨c, hc⟩
        have hcw : w ∈ c := (Finset.mem_filter.mp hc).2
        have hcψ : c ∈ ψ := (Finset.mem_filter.mp hc).1
        let u := negLit hcw.other
        have he : Edge2 ψ u w := by
          show s(negLit (negLit hcw.other), w) ∈ ψ
          rw [negLit_negLit, Sym2.eq_swap, Sym2.other_spec hcw]; exact hcψ
        have huY : u ∈ LitY := hmemY he
        have hss : LitY.filter (fun z => TReach2 ψ z u) ⊂ LitY.filter (fun z => TReach2 ψ z w) := by
          refine Finset.ssubset_iff_of_subset (fun z hz =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.tail he⟩) |>.mpr
            ⟨u, Finset.mem_filter.mpr ⟨huY, Relation.TransGen.single he⟩,
             fun hu' => psi_acyclic hmin hn u (Finset.mem_filter.mp hu').2⟩
        have hlt : (LitY.filter (fun z => TReach2 ψ z u)).card ≤ k :=
          Nat.lt_succ_iff.mp ((Finset.card_lt_card hss).trans_le hk)
        rcases ih u huY hlt with ⟨s, hsS, hrs⟩
        exact ⟨s, hsS, hrs.tail he⟩
  intro w hw; exact hind _ w hw le_rfl

theorem regular_step_reduction {n : ℕ} {X : Finset Var} {φ : Formula2}
    (hX : X.card = n) (hn : 4 ≤ n) (hmin : IsMinimal2 X φ)
    (hdeg2 : ∀ x ∈ X, litDeg φ (x, false) = 2)
    (hnoDirect : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → s((x, false), (y, false)) ∉ φ) :
    ∃ d, 2 ≤ d ∧ d ≤ Nat.sqrt n ∧ P2 (n - d) + 2 * d + 2 ≤ φ.card := by
  classical
  have hNoPos := minimal_no_pos_input hmin (by omega)
  let ψ := psiAux X φ
  have hψsub : ψ ⊆ φ := Finset.filter_subset _ _
  let Y_used := vars2 φ \ X
  let LitY : Finset Lit := Y_used.biUnion (fun y => {(y, true), (y, false)})
  let S := LitY.filter (fun l => litDeg ψ l = 0)
  have hLitY_iff : ∀ l : Lit, l ∈ LitY ↔ l.1 ∈ vars2 φ ∧ l.1 ∉ X := by
    intro l; simp only [LitY, Y_used, mem_biUnion, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ => by rcases h3 with rfl | rfl <;> exact ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨l.1, ⟨h1, h2⟩, by rcases l with ⟨v, b⟩; cases b <;> simp⟩⟩
  have hpartner : ∀ {x : Var} {w : Lit}, x ∈ X → s((x, false), w) ∈ φ → w ∈ LitY := by
    intro x w hx hc
    rw [hLitY_iff]
    refine ⟨mem_vars2.mpr ⟨_, hc, w, by simp, rfl⟩, fun hwX => ?_⟩
    rcases w with ⟨vw, bw⟩; simp only at hwX
    cases bw
    · by_cases hwx : vw = x
      · subst hwx; exact minimal_no_unit hmin (by omega) (vw, false) hc
      · exact hnoDirect x hx vw hwX (Ne.symm hwx) hc
    · exact hNoPos _ hc vw hwX (by simp)
  have hLitY_ne : LitY.Nonempty := by
    rcases Finset.card_pos.mp (by omega : 0 < X.card) with ⟨x, hx⟩
    have hpos : 0 < litDeg φ (x, false) := by rw [hdeg2 x hx]; omega
    rcases Finset.card_pos.mp hpos with ⟨c, hc⟩
    have hxmem : (x, false) ∈ c := (Finset.mem_filter.mp hc).2
    exact ⟨hxmem.other, hpartner hx ((Sym2.other_spec hxmem).symm ▸ (Finset.mem_filter.mp hc).1)⟩
  have hS_ne : S.Nonempty := by
    rcases hLitY_ne with ⟨w, hw⟩
    rcases exists_source_reach hmin (by omega) w hw with ⟨s, hs, _⟩
    exact ⟨s, hs⟩
  let Xl : Lit → Finset Var := fun l => X.filter (fun x => s((x, false), l) ∈ φ)
  have hXl_card : ∀ l ∈ S, (Xl l).card = litDeg φ l := by
    intro l hlS
    have hlX : l.1 ∉ X := (hLitY_iff l).mp (Finset.mem_filter.mp hlS).1 |>.2
    have hψ0 : litDeg ψ l = 0 := (Finset.mem_filter.mp hlS).2
    refine Finset.card_bij (fun x _ => s((x, false), l))
      (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, by simp⟩)
      (fun x1 hx1 x2 hx2 heq => by
        have hne1 : (x1, false) ≠ l := fun h => hlX (by rw [← congrArg Prod.fst h]; exact (Finset.mem_filter.mp hx1).1)
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact congrArg Prod.fst h1
        · exact absurd h1 hne1)
      (fun c hc => by
        have hcφ : c ∈ φ := (Finset.mem_filter.mp hc).1
        have hlc : l ∈ c := (Finset.mem_filter.mp hc).2
        have hnotψ : c ∉ ψ := fun hcψ => by
          have := Finset.card_pos.mpr ⟨c, Finset.mem_filter (p := fun c => l ∈ c) |>.mpr ⟨hcψ, hlc⟩⟩
          change _ < litDeg ψ l at this; omega
        have hex : ∃ x ∈ X, (x, false) ∈ c := by
          by_contra hall; push Not at hall; exact hnotψ (Finset.mem_filter.mpr ⟨hcφ, hall⟩)
        rcases hex with ⟨x, hx, hxc⟩
        have hne : (x, false) ≠ l := fun h => hlX (by rw [← congrArg Prod.fst h]; exact hx)
        have hceq : c = s((x, false), l) := sym2_eq_of_mem_mem hne hxc hlc
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hceq ▸ hcφ⟩, hceq.symm⟩)
  have hsrc_del : ∀ l ∈ S, 2 ≤ (Xl l).card ∧ P2 (n - (Xl l).card) + 2 * (Xl l).card + 2 ≤ φ.card := by
    intro l hlS
    have hlV : l.1 ∈ vars2 φ := (hLitY_iff l).mp (Finset.mem_filter.mp hlS).1 |>.1
    have hlX : l.1 ∉ X := (hLitY_iff l).mp (Finset.mem_filter.mp hlS).1 |>.2
    have hψ0 : litDeg ψ l = 0 := (Finset.mem_filter.mp hlS).2
    have hdeg_l : 2 ≤ (Xl l).card := by
      rw [hXl_card l hlS]; exact davis_putnam_degree hmin (by omega) hlV hlX
    have hdeg_nl : 2 ≤ litDeg φ (negLit l) :=
      davis_putnam_degree hmin (by omega) (by simpa using hlV) (by simpa using hlX)
    let φ' := φ.filter (fun c => (∀ x ∈ Xl l, (x, false) ∉ c) ∧ negLit l ∉ c)
    let D1 := φ.filter (fun c => ∃ x ∈ Xl l, (x, false) ∈ c)
    let D2 := φ.filter (fun c => negLit l ∈ c)
    have hdisj12 : Disjoint D1 D2 := Finset.disjoint_left.mpr fun c h1 h2 => by
      have hcφ : c ∈ φ := (Finset.mem_filter.mp h1).1
      rcases (Finset.mem_filter.mp h1).2 with ⟨x, hxXl, hxc⟩
      have hxX : x ∈ X := (Finset.mem_filter.mp hxXl).1
      have hxlφ : s((x, false), l) ∈ φ := (Finset.mem_filter.mp hxXl).2
      have hceq : c = s((x, false), negLit l) :=
        sym2_eq_of_mem_mem (fun h => hlX (by have hx : x = l.1 := by simpa using congrArg Prod.fst h
                                             exact hx ▸ hxX)) hxc (Finset.mem_filter.mp h2).2
      rcases hmin.1.1 x hxX with ⟨σ, hσ, hxT⟩
      have hT1 := ((satClause2_mk).mp (hσ _ hxlφ)).resolve_left (by simp [hxT])
      have hT2 := ((satClause2_mk).mp (hceq ▸ hσ c hcφ)).resolve_left (by simp [hxT])
      rw [evalLit_neg, hT1] at hT2; simp at hT2
    have hD1_card : D1.card = 2 * (Xl l).card := by
      have hbi : D1 = (Xl l).biUnion (fun x => φ.filter (fun c => (x, false) ∈ c)) := by
        ext c; simp only [D1, mem_filter, mem_biUnion]; tauto
      rw [hbi, Finset.card_biUnion]
      · have hsum2 : ∑ u ∈ Xl l, (φ.filter (fun c => (u, false) ∈ c)).card = ∑ _u ∈ Xl l, 2 :=
          Finset.sum_congr rfl (fun u hu => hdeg2 u (Finset.mem_filter.mp hu).1)
        rw [hsum2]; simp [mul_comm]
      · intro x1 hx1 x2 hx2 hne
        exact Finset.disjoint_left.mpr fun c h1 h2 =>
          hnoDirect x1 (Finset.mem_filter.mp hx1).1 x2 (Finset.mem_filter.mp hx2).1 hne
            (sym2_eq_of_mem_mem (by simp [hne]) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 ▸
              (Finset.mem_filter.mp h1).1)
    have hdisj_φ' : Disjoint φ' (D1 ∪ D2) := Finset.disjoint_left.mpr fun c h1 h2 => by
      rcases Finset.mem_filter.mp h1 with ⟨_, hA, hB⟩
      rcases Finset.mem_union.mp h2 with hD1 | hD2
      · rcases (Finset.mem_filter.mp hD1).2 with ⟨x, hx, hxc⟩; exact hA x hx hxc
      · exact hB (Finset.mem_filter.mp hD2).2
    have hcard_le : φ'.card + 2 * (Xl l).card + 2 ≤ φ.card := by
      have hle := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) : φ' ∪ (D1 ∪ D2) ⊆ φ)
      rw [Finset.card_union_of_disjoint hdisj_φ', Finset.card_union_of_disjoint hdisj12, hD1_card] at hle
      have hD2 : D2.card = litDeg φ (negLit l) := rfl
      omega
    have hgen' : IsGenPEnc2 (X \ Xl l) φ' := ⟨fun x hx =>
      let ⟨σ, hσ, hxT⟩ := hmin.1.1 x (Finset.mem_sdiff.mp hx).1
      ⟨σ, fun c hc => hσ c (Finset.mem_filter.mp hc).1, hxT⟩,
      fun a ha b hb hab σ hσ => by
        let σ' : Var → Bool := fun v => if v ∈ Xl l then false else if v = l.1 then !l.2 else σ v
        have hSat' : Sat2 σ' φ := fun c hc => by
          by_cases h1 : ∃ x ∈ Xl l, (x, false) ∈ c
          · rcases h1 with ⟨x, hx, hxc⟩; exact ⟨(x, false), hxc, by simp [σ', hx]⟩
          · by_cases h2 : negLit l ∈ c
            · have hnlXl : l.1 ∉ Xl l := fun hm => hlX (Finset.mem_filter.mp hm).1
              exact ⟨negLit l, h2, by simp [σ', hnlXl]⟩
            · push Not at h1
              have hc' : c ∈ φ' := Finset.mem_filter.mpr ⟨hc, h1, h2⟩
              have hlc_not : l ∉ c := fun hlc => by
                by_cases hcψ : c ∈ ψ
                · have hpos := Finset.card_pos.mpr ⟨c, Finset.mem_filter (p := fun c => l ∈ c) |>.mpr ⟨hcψ, hlc⟩⟩
                  change _ < litDeg ψ l at hpos; omega
                · have hex : ∃ x ∈ X, (x, false) ∈ c := by
                    by_contra hall; push Not at hall; exact hcψ (Finset.mem_filter.mpr ⟨hc, hall⟩)
                  rcases hex with ⟨x, hx, hxc⟩
                  have hceq := sym2_eq_of_mem_mem
                    (fun h => hlX (by rw [← congrArg Prod.fst h]; exact hx)) hxc hlc
                  exact h1 x (Finset.mem_filter.mpr ⟨hx, hceq ▸ hc⟩) hxc
              rcases hσ c hc' with ⟨u, hu, huT⟩
              have hu1 : u.1 ∉ Xl l := fun huXl => by
                rcases u with ⟨vu, bu⟩; cases bu
                · exact h1 vu huXl hu
                · exact hNoPos c hc vu (Finset.mem_filter.mp huXl).1 hu
              have hu2 : u.1 ≠ l.1 := fun huv => by
                rcases u with ⟨vu, bu⟩; rcases l with ⟨vl, bl⟩
                simp only at huv; subst huv; cases bu <;> cases bl <;> simp_all
              exact ⟨u, hu, by rw [evalLit_eq_true]; simp only [σ', hu1, hu2, ↓reduceIte]; exact evalLit_eq_true.mp huT⟩
        have hres := hmin.1.2 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hab σ' hSat'
        have ha1 : a ∉ Xl l := (Finset.mem_sdiff.mp ha).2
        have hb1 : b ∉ Xl l := (Finset.mem_sdiff.mp hb).2
        have ha2 : a ≠ l.1 := fun h => hlX (h ▸ (Finset.mem_sdiff.mp ha).1)
        have hb2 : b ≠ l.1 := fun h => hlX (h ▸ (Finset.mem_sdiff.mp hb).1)
        simpa [σ', ha1, hb1, ha2, hb2] using hres⟩
    have hcardX' : (X \ Xl l).card = n - (Xl l).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hX]
    exact ⟨hdeg_l, by have := P2_le hcardX' hgen'; omega⟩
  rcases Finset.exists_min_image S (fun u => (Xl u).card) hS_ne with ⟨v, hvS, hvMin⟩
  rcases hsrc_del v hvS with ⟨hd2, hrec⟩
  have hex_w : ∀ x ∈ Xl v, ∃ w ∈ LitY, w ≠ v ∧ s((x, false), w) ∈ φ := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
    have hxv : s((x, false), v) ∈ φ := (Finset.mem_filter.mp hx).2
    have h2 : (φ.filter (fun c => (x, false) ∈ c)).card = 2 := hdeg2 x hxX
    rcases Finset.exists_mem_ne (by omega : 1 < (φ.filter (fun c => (x, false) ∈ c)).card)
      s((x, false), v) with ⟨c2, hc2, hc2ne⟩
    have hx2 : (x, false) ∈ c2 := (Finset.mem_filter.mp hc2).2
    have hc2φ : c2 ∈ φ := (Finset.mem_filter.mp hc2).1
    have hspec : s((x, false), hx2.other) = c2 := Sym2.other_spec hx2
    refine ⟨hx2.other, hpartner hxX (hspec.symm ▸ hc2φ), ?_, hspec.symm ▸ hc2φ⟩
    intro heq; apply hc2ne; rw [← hspec, heq]
  choose wfn hwY hwne hwφ using fun (x : { x // x ∈ Xl v }) => hex_w x.1 x.2
  have hpair_psi : ∀ (x1 x2 : { x // x ∈ Xl v }), x1 ≠ x2 →
      Reach2 ψ (wfn x1) (negLit (wfn x2)) := by
    intro x1 x2 hne
    have h12 : x1.1 ≠ x2.1 := fun h => hne (Subtype.ext h)
    have hx1X : x1.1 ∈ X := (Finset.mem_filter.mp x1.2).1
    have hx2X : x2.1 ∈ X := (Finset.mem_filter.mp x2.2).1
    have hex : ∃ k, Path2 φ k (x1.1, true) (x2.1, false) :=
      reach2_iff_path2.mp (minimal_reach_inputs hmin (by omega) hx1X hx2X h12)
    have hfrom : ∀ m, Path2 φ m (x1.1, true) (x2.1, false) →
        (∀ m' < m, ¬ Path2 φ m' (x1.1, true) (x2.1, false)) →
        Reach2 ψ (wfn x1) (negLit (wfn x2)) := by
      intro m hpm hminm
      have hmid_psi : ∀ {k j u}, j + k = m → 1 ≤ j → 1 ≤ k →
          Path2 φ j (x1.1, true) u → Path2 φ k u (x2.1, false) →
          ∃ z', Edge2 φ z' (x2.1, false) ∧ Reach2 ψ u z' := by
        intro k
        induction k with
        | zero => intro _ _ _ _ h1 _ _; omega
        | succ k ih =>
          intro j u hjk hj1 _ hju hp
          cases hp with
          | step he hp' =>
            rename_i u'
            cases k with
            | zero => cases hp'; exact ⟨u, he, Relation.ReflTransGen.refl⟩
            | succ k' =>
              have hno_X : ∀ a : Lit, ∀ m1 m2, m1 + m2 = m → 1 ≤ m1 → 1 ≤ m2 →
                  Path2 φ m1 (x1.1, true) a → Path2 φ m2 a (x2.1, false) → a.1 ∉ X := by
                intro a m1 m2 hsum hm1 hm2 hp1 hp2 haX
                rcases a with ⟨va, ba⟩; cases ba
                · by_cases hv2 : va = x2.1
                  · subst hv2; exact hminm m1 (by omega) hp1
                  · have hr1 := reach2_iff_path2.mpr ⟨m2, hp2⟩
                    have hr2 : Reach2 φ (x2.1, true) (va, true) := by simpa using reach2_contrapos hr1
                    exact minimal_no_reach_neg hmin (by omega) (x2.1, true)
                      (hr2.trans (minimal_reach_inputs hmin (by omega) haX hx2X hv2))
                · by_cases hv1 : va = x1.1
                  · subst hv1; exact hminm m2 (by omega) hp2
                  · have hr1 := reach2_iff_path2.mpr ⟨m1, hp1⟩
                    exact minimal_no_reach_neg hmin (by omega) (x1.1, true)
                      (hr1.trans (minimal_reach_inputs hmin (by omega) haX hx1X hv1))
              have huX := hno_X u j (k' + 2) hjk hj1 (by omega) hju (Path2.step he hp')
              have hu'X := hno_X u' (j + 1) (k' + 1) (by omega) (by omega) (by omega)
                (path2_snoc hju he) hp'
              have heψ : Edge2 ψ u u' := Finset.mem_filter.mpr ⟨he, fun z hz hzm => by
                rcases Sym2.mem_iff.mp hzm with h1 | h2
                · have hzu : z = u.1 := by simpa using congrArg Prod.fst h1
                  exact huX (hzu ▸ hz)
                · exact hu'X (by rw [← congrArg Prod.fst h2]; exact hz)⟩
              rcases ih (by omega) (by omega) (by omega) (path2_snoc hju he) hp' with ⟨z', hz', hrz'⟩
              exact ⟨z', hz', Relation.ReflTransGen.head heψ hrz'⟩
      have hpath0 : ∀ {a b}, Path2 φ 0 a b → a = b := by intro a b h; cases h; rfl
      have hpathS : ∀ {k a b}, Path2 φ (k + 1) a b → ∃ z, Edge2 φ a z ∧ Path2 φ k z b := by
        intro k a b h; cases h with | step he hp => exact ⟨_, he, hp⟩
      rcases m with _ | m1
      · have h0 := hpath0 hpm; simp at h0
      · rcases hpathS hpm with ⟨z, he1, hp1⟩
        rcases m1 with _ | m2
        · have h1 := hpath0 hp1; subst h1
          exact absurd (by simpa [Edge2] using he1) (hnoDirect x1.1 hx1X x2.1 hx2X h12)
        · rcases hmid_psi (j := 1) (k := m2 + 1) (by omega) le_rfl (by omega)
            (Path2.step he1 (Path2.zero _)) hp1 with ⟨z', hz', hrzz'⟩
          have htwo : ∀ (x : { x // x ∈ Xl v }) (l : Lit), s((x.1, false), l) ∈ φ → l = v ∨ l = wfn x := by
            intro x l hlφ
            have hxX := (Finset.mem_filter.mp x.2).1
            have hxv := (Finset.mem_filter.mp x.2).2
            have hpair : φ.filter (fun c => (x.1, false) ∈ c) = {s((x.1, false), v), s((x.1, false), wfn x)} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro c hc
                rcases Finset.mem_insert.mp hc with rfl | hc'
                · exact Finset.mem_filter.mpr ⟨hxv, by simp⟩
                · rw [Finset.mem_singleton.mp hc']; exact Finset.mem_filter.mpr ⟨hwφ x, by simp⟩
              · change litDeg φ (x.1, false) ≤ _
                rw [hdeg2 x.1 hxX, Finset.card_pair]
                intro heq
                have hvX := ((hLitY_iff v).mp (Finset.mem_filter.mp hvS).1).2
                rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hwne x h2.symm
                · exact hvX (by rw [congrArg Prod.fst h2]; exact hxX)
            have hmem : s((x.1, false), l) ∈ ({s((x.1, false), v), s((x.1, false), wfn x)} : Finset Clause2) :=
              hpair ▸ Finset.mem_filter.mpr ⟨hlφ, by simp⟩
            rcases Finset.mem_insert.mp hmem with heq | heq
            · left; rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2
              · exfalso; exact ((hLitY_iff v).mp (Finset.mem_filter.mp hvS).1).2
                  (by rw [← congrArg Prod.fst h1]; exact hxX)
            · right; rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp heq) with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2
              · exfalso; exact ((hLitY_iff (wfn x)).mp (hwY x)).2
                  (by rw [← congrArg Prod.fst h1]; exact hxX)
          have hz_cases : z = v ∨ z = wfn x1 := htwo x1 z (by simpa [Edge2] using he1)
          have hz'_cases : negLit z' = v ∨ negLit z' = wfn x2 :=
            htwo x2 (negLit z') (by simpa [Edge2, Sym2.eq_swap] using hz')
          have hrφ : Reach2 φ z z' := reach2_mono hψsub hrzz'
          rcases hz_cases with hzv | hzw <;> rcases hz'_cases with h' | h'
          · have hz'eq : z' = negLit v := negLit_eq_iff.mp h'
            rw [hzv, hz'eq] at hrφ
            exact False.elim (minimal_no_reach_neg hmin (by omega) v hrφ)
          · have hz'eq : z' = negLit (wfn x2) := negLit_eq_iff.mp h'
            rw [hzv, hz'eq] at hrφ
            rcases hmin.1.1 x2.1 hx2X with ⟨σ, hσ, hx2T⟩
            have hvT := ((satClause2_mk).mp (hσ _ (Finset.mem_filter.mp x2.2).2)).resolve_left (by simp [hx2T])
            have hwT := ((satClause2_mk).mp (hσ _ (hwφ x2))).resolve_left (by simp [hx2T])
            have hbot := reach2_sound hrφ hσ hvT
            rw [evalLit_neg, hwT] at hbot; simp at hbot
          · have hz'eq : z' = negLit v := negLit_eq_iff.mp h'
            rw [hzw, hz'eq] at hrφ
            rcases hmin.1.1 x1.1 hx1X with ⟨σ, hσ, hx1T⟩
            have hvT := ((satClause2_mk).mp (hσ _ (Finset.mem_filter.mp x1.2).2)).resolve_left (by simp [hx1T])
            have hwT := ((satClause2_mk).mp (hσ _ (hwφ x1))).resolve_left (by simp [hx1T])
            have hbot := reach2_sound hrφ hσ hwT
            rw [evalLit_neg, hvT] at hbot; simp at hbot
          · have hz'eq : z' = negLit (wfn x2) := negLit_eq_iff.mp h'
            rw [hzw, hz'eq] at hrzz'
            exact hrzz'
    exact hfrom (Nat.find hex) (Nat.find_spec hex) (fun m hm => Nat.find_min hex hm)
  choose sfn hsS hsReach using fun (x : { x // x ∈ Xl v }) =>
    exists_source_reach hmin (by omega) (wfn x) (hwY x)
  have hs_reach_neg : ∀ (x1 x2 : { x // x ∈ Xl v }), x1 ≠ x2 →
      Reach2 φ (sfn x1) (negLit (sfn x2)) := fun x1 x2 hne =>
    reach2_mono hψsub ((hsReach x1).trans ((hpair_psi x1 x2 hne).trans (reach2_contrapos (hsReach x2))))
  have hs_inj : Function.Injective sfn := fun x1 x2 heq => by
    by_contra hne; have hr := hs_reach_neg x1 x2 hne; rw [heq] at hr
    exact minimal_no_reach_neg hmin (by omega) (sfn x2) hr
  let Iv : Finset Lit := (Xl v).attach.image sfn
  have hIv_sub : Iv ⊆ S := fun u hu => by rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; exact hsS x
  have hIv_card : Iv.card = (Xl v).card := by rw [Finset.card_image_of_injective _ hs_inj, Finset.card_attach]
  have hIv_disj : Set.PairwiseDisjoint (Iv : Set Lit) Xl := fun u1 hu1 u2 hu2 hne => by
    rcases Finset.mem_image.mp hu1 with ⟨x1, _, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨x2, _, rfl⟩
    have hr := hs_reach_neg x1 x2 (fun h => hne (congrArg sfn h))
    exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rcases hmin.1.1 z (Finset.mem_filter.mp hz1).1 with ⟨σ, hσ, hzT⟩
      have hT1 := ((satClause2_mk).mp (hσ _ (Finset.mem_filter.mp hz1).2)).resolve_left (by simp [hzT])
      have hT2 := ((satClause2_mk).mp (hσ _ (Finset.mem_filter.mp hz2).2)).resolve_left (by simp [hzT])
      have hbot := reach2_sound hr hσ hT1; rw [evalLit_neg, hT2] at hbot; simp at hbot
  have hsq : (Xl v).card * (Xl v).card ≤ n := by
    calc (Xl v).card * (Xl v).card = Iv.card * (Xl v).card := by rw [hIv_card]
      _ = ∑ _u ∈ Iv, (Xl v).card := by simp
      _ ≤ ∑ u ∈ Iv, (Xl u).card := Finset.sum_le_sum (fun u hu => hvMin u (hIv_sub hu))
      _ = (Iv.biUnion Xl).card := (Finset.card_biUnion hIv_disj).symm
      _ ≤ X.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
      _ = n := hX
  exact ⟨(Xl v).card, hd2, Nat.le_sqrt.mpr hsq, hrec⟩

theorem P2_step_recurrence {n : ℕ} (hn : 4 ≤ n) :
    P2 (n - 1) + 3 ≤ P2 n ∨
    ∃ d, 2 ≤ d ∧ d ≤ Nat.sqrt n ∧ P2 (n - d) + 2 * d + 2 ≤ P2 n := by
  classical
  rcases exists_minimizer n with ⟨X, φ, hX, hφ, hcard⟩
  have hmin : IsMinimal2 X φ := minimizer_isMinimal2 hX hφ hcard
  have hNoPos := minimal_no_pos_input hmin (by omega)
  by_cases hhigh : ∃ x ∈ X, 3 ≤ litDeg φ (x, false)
  · left
    rcases hhigh with ⟨x, hx, hdeg3⟩
    have hdel := delete_input_var hφ hNoPos hx
    have hX1 : (X.erase x).card = n - 1 := by rw [Finset.card_erase_of_mem hx, hX]
    have hle := P2_le hX1 hdel.1; omega
  · push Not at hhigh
    have hdeg2 : ∀ x ∈ X, litDeg φ (x, false) = 2 := fun x hx => by
      have hge1 := no_pos_input_litDeg_pos hφ (by omega) hNoPos hx
      have hle2 : litDeg φ (x, false) ≤ 2 := by have := hhigh x hx; omega
      by_contra hne2
      rcases single_clause_collapse hφ (by omega) hNoPos hx (by omega) with ⟨φ', hgen', hlt'⟩
      exact absurd (hmin.2 φ' hgen') (by omega)
    by_cases hdir : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ s((x, false), (y, false)) ∈ φ
    · left; rcases hdir with ⟨x, hx, y, hy, hxy, hmem⟩
      rw [← hcard]; exact direct_input_clause_reduction hX hn hmin hdeg2 hx hy hxy hmem
    · right; push Not at hdir; rw [← hcard]
      exact regular_step_reduction hX hn hmin hdeg2 hdir

end TwoCnfAmo
