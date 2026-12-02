import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# TwoCnfAmo.Model — Flat 2-CNF / CNF `AtMostOne` Model, 2-SAT Completeness, and Majority Barrier

Primary source:
- Andrew Krapivin, Benjamin Przybocki, Bernardo Subercaseaux, *"Near-Optimal Encodings of
  Cardinality Constraints"*, `arXiv:2603.28954v2` (SAT 2026, LIPIcs Vol. 377, pp. 23:1–23:17):
  Section 2 Def. 1 (SAT Def. 5) CNF encodings, Appendix B Def. 3 generalized P-encodings,
  and Section 6 conjecture (`P_2(n) ≥ 2n + 4√n - o(√n)`).

Flat non-dependent representation (`Var := ℕ`, `Lit := ℕ × Bool`, `Clause2 := Sym2 Lit`,
`Formula2 := Finset Clause2`, `CNF := Finset (Finset Lit)`, input variable set `X : Finset ℕ`).
Contains:
1. Uniform width-`≤ 2` bridge `cnf2_to_formula2` linking general `CNF` to `Formula2`.
2. Direct encoding witness, `P2 n`, and existence of minimizers.
3. Self-contained 2-SAT implication-digraph soundness & completeness (`reach2_sound`, `two_sat_complete`).
4. Minimality preprocessing (Step 1): no tautologies, no forced literals, no unit clauses,
   `Reach2 φ (x, true) (y, false)`, and no positive input literals.
5. Formalized classical corollary of T. J. Schaefer (STOC 1978) (`no_two_cnf_atMostK`): for all
   `2 ≤ k < X.card`, no width-`≤ 2` CNF encodes `AtMostK X k` (bijunctive majority-closure uniqueness).
-/

namespace TwoCnfAmo

open Finset

/-! ### 1. Flat Syntax & Semantics (`Var := ℕ`) -/

abbrev Var := ℕ
abbrev Lit := ℕ × Bool
abbrev Clause2 := Sym2 Lit
abbrev Formula2 := Finset Clause2
abbrev CNF := Finset (Finset Lit)

@[simp] def negLit (l : Lit) : Lit := (l.1, !l.2)

@[simp] theorem negLit_negLit (l : Lit) : negLit (negLit l) = l := by
  cases l; simp

theorem negLit_ne_self (l : Lit) : negLit l ≠ l := by
  cases l with | mk v b => cases b <;> simp

theorem negLit_injective : Function.Injective negLit := by
  intro a b h; have := congrArg negLit h; simpa using this

@[simp] theorem negLit_inj {a b : Lit} : negLit a = negLit b ↔ a = b :=
  negLit_injective.eq_iff

theorem negLit_eq_iff {a b : Lit} : negLit a = b ↔ a = negLit b := by
  constructor <;> intro h <;> subst h <;> simp

def evalLit (σ : Var → Bool) (l : Lit) : Bool := (σ l.1 == l.2)

@[simp] theorem evalLit_eq_true {σ : Var → Bool} {l : Lit} :
    evalLit σ l = true ↔ σ l.1 = l.2 := by
  simp [evalLit]

@[simp] theorem evalLit_eq_false {σ : Var → Bool} {l : Lit} :
    evalLit σ l = false ↔ σ l.1 ≠ l.2 := by
  simp [evalLit]

@[simp] theorem evalLit_neg (σ : Var → Bool) (l : Lit) :
    evalLit σ (negLit l) = !(evalLit σ l) := by
  cases l with | mk v b => unfold evalLit negLit; cases σ v <;> cases b <;> rfl

@[simp] theorem evalLit_pos (σ : Var → Bool) (v : Var) : evalLit σ (v, true) = σ v := by
  unfold evalLit; cases σ v <;> rfl

@[simp] theorem evalLit_neg_var (σ : Var → Bool) (v : Var) : evalLit σ (v, false) = !(σ v) := by
  unfold evalLit; cases σ v <;> rfl

def SatClause2 (σ : Var → Bool) (c : Clause2) : Prop := ∃ l ∈ c, evalLit σ l = true
def Sat2 (σ : Var → Bool) (φ : Formula2) : Prop := ∀ c ∈ φ, SatClause2 σ c
def SatClause (σ : Var → Bool) (c : Finset Lit) : Prop := ∃ l ∈ c, evalLit σ l = true
def SatCNF (σ : Var → Bool) (φ : CNF) : Prop := ∀ c ∈ φ, SatClause σ c

@[simp] theorem satClause2_mk {σ : Var → Bool} {a b : Lit} :
    SatClause2 σ s(a, b) ↔ evalLit σ a = true ∨ evalLit σ b = true := by
  simp [SatClause2]

def clauseVars (c : Clause2) : Finset Var :=
  c.lift ⟨fun a b => {a.1, b.1}, fun a b => by dsimp; rw [Finset.pair_comm]⟩

theorem mem_clauseVars {c : Clause2} {v : Var} :
    v ∈ clauseVars c ↔ ∃ l ∈ c, l.1 = v := by
  induction c using Sym2.ind with
  | _ a b =>
    simp only [clauseVars, Sym2.lift_mk, mem_insert, mem_singleton, Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩
    · rintro ⟨l, rfl | rfl, rfl⟩ <;> simp

def vars2 (φ : Formula2) : Finset Var := φ.biUnion clauseVars

theorem mem_vars2 {φ : Formula2} {v : Var} :
    v ∈ vars2 φ ↔ ∃ c ∈ φ, ∃ l ∈ c, l.1 = v := by
  simp [vars2, mem_clauseVars]

/-! ### 2. Cardinality Constraints, Generalized P-Encodings, `P2`, & Width-`≤ 2` Bridge -/

def AtMostK (X : Finset Var) (k : ℕ) (τ : Var → Bool) : Prop :=
  (X.filter (fun v => τ v = true)).card ≤ k

def AtMostOne (X : Finset Var) (τ : Var → Bool) : Prop := AtMostK X 1 τ

def IsEnc (f : (Var → Bool) → Prop) (X : Finset Var) (φ : CNF) : Prop :=
  ∀ τ : Var → Bool, f τ ↔ ∃ σ : Var → Bool, (∀ v ∈ X, σ v = τ v) ∧ SatCNF σ φ

def IsAmoEnc (X : Finset Var) (φ : CNF) : Prop := IsEnc (AtMostOne X) X φ

def IsEnc2 (f : (Var → Bool) → Prop) (X : Finset Var) (φ : Formula2) : Prop :=
  ∀ τ : Var → Bool, f τ ↔ ∃ σ : Var → Bool, (∀ v ∈ X, σ v = τ v) ∧ Sat2 σ φ

def IsGenPEnc (X : Finset Var) (φ : CNF) : Prop :=
  (∀ x ∈ X, ∃ σ, SatCNF σ φ ∧ σ x = true) ∧
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ σ, SatCNF σ φ → σ x = false ∨ σ y = false)

def IsGenPEnc2 (X : Finset Var) (φ : Formula2) : Prop :=
  (∀ x ∈ X, ∃ σ, Sat2 σ φ ∧ σ x = true) ∧
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ σ, Sat2 σ φ → σ x = false ∨ σ y = false)

theorem isAmoEnc_to_isGenPEnc {X : Finset Var} {φ : CNF} (h : IsAmoEnc X φ) :
    IsGenPEnc X φ := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy σ hσ => ?_⟩
  · have hτ : AtMostOne X (fun v => decide (v = x)) := by
      have hsub : X.filter (fun v => decide (v = x) = true) ⊆ {x} := by
        intro v hv; simp_all
      exact (Finset.card_le_card hsub).trans (by simp)
    rcases (h _).mp hτ with ⟨σ, hEq, hSat⟩
    exact ⟨σ, hSat, by simpa using hEq x hx⟩
  · by_contra hcontra
    push Not at hcontra
    have hxT : σ x = true := by cases h1 : σ x <;> simp_all
    have hyT : σ y = true := by cases h2 : σ y <;> simp_all
    have hamo : AtMostOne X σ := (h σ).mpr ⟨σ, fun _ _ => rfl, hσ⟩
    have hsub : ({x, y} : Finset Var) ⊆ X.filter (fun v => σ v = true) := by
      intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [hx, hy, hxT, hyT]
    have h2 : 2 ≤ (X.filter (fun v => σ v = true)).card := by
      calc 2 = ({x, y} : Finset Var).card := (Finset.card_pair hxy).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact absurd (h2.trans hamo) (by decide)

open Classical in
noncomputable def finsetToClause2 (c : Finset Lit) : Clause2 :=
  if h1 : ∃ a, c = {a} then s(h1.choose, h1.choose)
  else if h2 : ∃ a b, c = {a, b} then s(h2.choose, h2.choose_spec.choose)
  else s((0, false), (0, false))

theorem mem_finsetToClause2 {c : Finset Lit} (hne : c ≠ ∅) (hcard : c.card ≤ 2) (l : Lit) :
    l ∈ finsetToClause2 c ↔ l ∈ c := by
  have hpos : 0 < c.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hcases : c.card = 1 ∨ c.card = 2 := by omega
  unfold finsetToClause2
  split_ifs with h1 h2
  · have hc1 := h1.choose_spec
    conv_rhs => rw [hc1]
    simp
  · have hc2 := h2.choose_spec.choose_spec
    conv_rhs => rw [hc2]
    simp
  · exfalso
    rcases hcases with hc1 | hc2
    · exact h1 (Finset.card_eq_one.mp hc1)
    · rcases Finset.card_eq_two.mp hc2 with ⟨a, b, _, hab⟩
      exact h2 ⟨a, b, hab⟩

theorem cnf2_to_formula2 {φ : CNF} (hne : ∅ ∉ φ) (hw : ∀ c ∈ φ, c.card ≤ 2) :
    ∃ φ' : Formula2, φ'.card ≤ φ.card ∧ ∀ σ, Sat2 σ φ' ↔ SatCNF σ φ := by
  classical
  refine ⟨φ.image finsetToClause2, Finset.card_image_le, fun σ => ?_⟩
  constructor
  · intro h c hc
    have hcne : c ≠ ∅ := fun he => hne (he ▸ hc)
    rcases h (finsetToClause2 c) (Finset.mem_image_of_mem _ hc) with ⟨l, hl, hval⟩
    exact ⟨l, (mem_finsetToClause2 hcne (hw c hc) l).mp hl, hval⟩
  · intro h c' hc'
    rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    have hcne : c ≠ ∅ := fun he => hne (he ▸ hc)
    rcases h c hc with ⟨l, hl, hval⟩
    exact ⟨l, (mem_finsetToClause2 hcne (hw c hc) l).mpr hl, hval⟩

def directEnc2 (X : Finset Var) : Formula2 :=
  ((X ×ˢ X).filter (fun p => p.1 ≠ p.2)).image (fun p => s((p.1, false), (p.2, false)))

theorem directEnc2_isGenPEnc2 (X : Finset Var) : IsGenPEnc2 X (directEnc2 X) := by
  refine ⟨fun x hx => ⟨fun v => decide (v = x), ?_, by simp⟩, fun x hx y hy hxy σ hσ => ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [mem_filter, mem_product] at hab
    rw [satClause2_mk]
    by_cases hax : a = x
    · right; have hbx : b ≠ x := by rintro rfl; exact hab.2 hax
      simp [hbx]
    · left; simp [hax]
  · have hmem : s((x, false), (y, false)) ∈ directEnc2 X :=
      Finset.mem_image.mpr ⟨(x, y), by simp [hx, hy, hxy], rfl⟩
    have hsat := (satClause2_mk).mp (hσ _ hmem)
    simpa using hsat

noncomputable def P2 (n : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ (X : Finset Var) (φ : Formula2), X.card = n ∧ IsGenPEnc2 X φ ∧ φ.card = k }

theorem P2_set_nonempty (n : ℕ) :
    { k : ℕ | ∃ (X : Finset Var) (φ : Formula2), X.card = n ∧ IsGenPEnc2 X φ ∧ φ.card = k }.Nonempty :=
  ⟨(directEnc2 (Finset.range n)).card, Finset.range n, directEnc2 (Finset.range n),
    Finset.card_range n, directEnc2_isGenPEnc2 _, rfl⟩

theorem P2_le {n : ℕ} {X : Finset Var} {φ : Formula2} (hX : X.card = n) (hφ : IsGenPEnc2 X φ) :
    P2 n ≤ φ.card :=
  Nat.sInf_le ⟨X, φ, hX, hφ, rfl⟩

theorem exists_minimizer (n : ℕ) :
    ∃ (X : Finset Var) (φ : Formula2), X.card = n ∧ IsGenPEnc2 X φ ∧ φ.card = P2 n :=
  Nat.sInf_mem (P2_set_nonempty n)

theorem P2_le_cnf {n : ℕ} (hn : 1 ≤ n) {X : Finset Var} {φ : CNF}
    (hX : X.card = n) (hw : ∀ c ∈ φ, c.card ≤ 2) (hφ : IsGenPEnc X φ) :
    P2 n ≤ φ.card := by
  have hneX : X.Nonempty := Finset.card_pos.mp (by omega)
  rcases hneX with ⟨x, hx⟩
  rcases hφ.1 x hx with ⟨σ, hσ, _⟩
  have hne : ∅ ∉ φ := fun h0 => by rcases hσ ∅ h0 with ⟨l, hl, _⟩; simp at hl
  rcases cnf2_to_formula2 hne hw with ⟨φ', hcard, hiff⟩
  have hφ' : IsGenPEnc2 X φ' :=
    ⟨fun a ha => let ⟨τ, hτ, haT⟩ := hφ.1 a ha; ⟨τ, (hiff τ).mpr hτ, haT⟩,
     fun a ha b hb hab τ hτ => hφ.2 a ha b hb hab τ ((hiff τ).mp hτ)⟩
  exact (P2_le hX hφ').trans hcard

/-! ### 3. Self-Contained 2-SAT Implication-Digraph Completeness -/

def Edge2 (φ : Formula2) (u v : Lit) : Prop := s(negLit u, v) ∈ φ
abbrev Reach2 (φ : Formula2) : Lit → Lit → Prop := Relation.ReflTransGen (Edge2 φ)
abbrev TReach2 (φ : Formula2) : Lit → Lit → Prop := Relation.TransGen (Edge2 φ)

theorem edge2_symm {φ : Formula2} {u v : Lit} (h : Edge2 φ u v) :
    Edge2 φ (negLit v) (negLit u) := by
  simpa [Edge2, Sym2.eq_swap] using h

theorem reach2_contrapos {φ : Formula2} {u v : Lit} (h : Reach2 φ u v) :
    Reach2 φ (negLit v) (negLit u) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (edge2_symm hstep) ih

theorem treach2_contrapos {φ : Formula2} {u v : Lit} (h : TReach2 φ u v) :
    TReach2 φ (negLit v) (negLit u) := by
  induction h with
  | single hstep => exact Relation.TransGen.single (edge2_symm hstep)
  | tail _ hstep ih => exact Relation.TransGen.head (edge2_symm hstep) ih

theorem edge2_sound {φ : Formula2} {u v : Lit} {σ : Var → Bool}
    (he : Edge2 φ u v) (hσ : Sat2 σ φ) (hu : evalLit σ u = true) : evalLit σ v = true := by
  have hs := (satClause2_mk).mp (hσ _ he)
  rw [evalLit_neg, hu] at hs
  exact hs.resolve_left (by decide)

theorem reach2_sound {φ : Formula2} {u v : Lit} {σ : Var → Bool}
    (hr : Reach2 φ u v) (hσ : Sat2 σ φ) (hu : evalLit σ u = true) : evalLit σ v = true := by
  induction hr with
  | refl => exact hu
  | tail _ hstep ih => exact edge2_sound hstep hσ ih

theorem two_sat_complete {φ : Formula2} (hNoContra : ∀ l : Lit, ¬ Reach2 φ l (negLit l))
    {a b : Lit} (hab : ¬ Reach2 φ a (negLit b)) :
    ∃ σ : Var → Bool, Sat2 σ φ ∧ evalLit σ a = true ∧ evalLit σ b = true := by
  classical
  have hExtend : ∀ (S : Finset Var) (T : Set Lit),
      (∀ l, l ∈ T → negLit l ∉ T) → (∀ u v, u ∈ T → Edge2 φ u v → v ∈ T) →
      ∃ T' : Set Lit, T ⊆ T' ∧ (∀ l, l ∈ T' → negLit l ∉ T') ∧
        (∀ u v, u ∈ T' → Edge2 φ u v → v ∈ T') ∧
        (∀ v ∈ S, (v, true) ∈ T' ∨ (v, false) ∈ T') := by
    intro S
    induction S using Finset.induction with
    | empty => intro T hc hcl; exact ⟨T, subset_rfl, hc, hcl, by simp⟩
    | @insert v S _ ih =>
      intro T hc hcl
      rcases ih T hc hcl with ⟨T1, hsub, hc1, hcl1, hcov1⟩
      have hclR : ∀ u w, u ∈ T1 → Reach2 φ u w → w ∈ T1 := by
        intro u w hu hr; induction hr with
        | refl => exact hu
        | tail _ hs ih' => exact hcl1 _ _ ih' hs
      by_cases hv : (v, true) ∈ T1 ∨ (v, false) ∈ T1
      · refine ⟨T1, hsub, hc1, hcl1, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS; exact hv; exact hcov1 w hwS
      · push Not at hv
        let T2 : Set Lit := T1 ∪ { z | Reach2 φ (v, true) z }
        refine ⟨T2, hsub.trans Set.subset_union_left, ?_, ?_, ?_⟩
        · rintro l (hl | hl) (hnl | hnl)
          · exact hc1 l hl hnl
          · exact hv.2 (hclR l (v, false) hl (by simpa using reach2_contrapos hnl))
          · exact hv.2 (hclR (negLit l) (v, false) hnl (by simpa using reach2_contrapos hl))
          · exact hNoContra (v, true) (hl.trans (by simpa using reach2_contrapos hnl))
        · rintro u w (hu | hu) he
          · exact Or.inl (hcl1 u w hu he)
          · exact Or.inr (hu.tail he)
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwS
          · exact Or.inl (Or.inr Relation.ReflTransGen.refl)
          · exact (hcov1 w hwS).imp Or.inl Or.inl
  let T0 : Set Lit := { z | Reach2 φ a z ∨ Reach2 φ b z }
  have hT0c : ∀ l, l ∈ T0 → negLit l ∉ T0 := by
    rintro l (hl | hl) (hnl | hnl)
    · exact hNoContra a (hl.trans (by simpa using reach2_contrapos hnl))
    · exact hab (hl.trans (by simpa using reach2_contrapos hnl))
    · exact hab (hnl.trans (by simpa using reach2_contrapos hl))
    · exact hNoContra b (hl.trans (by simpa using reach2_contrapos hnl))
  have hT0cl : ∀ u v, u ∈ T0 → Edge2 φ u v → v ∈ T0 := fun _ _ hu he =>
    hu.imp (fun h => h.tail he) (fun h => h.tail he)
  rcases hExtend (vars2 φ) T0 hT0c hT0cl with ⟨T, hsub, hcons, hclosed, hcov⟩
  let σ : Var → Bool := fun v => decide ((v, true) ∈ T)
  have hTtrue : ∀ l ∈ T, evalLit σ l = true := by
    rintro ⟨v, b⟩ hl
    cases b
    · have hnt : (v, true) ∉ T := fun ht => hcons (v, true) ht hl
      simp [σ, hnt]
    · simp [σ, hl]
  refine ⟨σ, fun c hc => ?_, hTtrue a (hsub (Or.inl Relation.ReflTransGen.refl)),
    hTtrue b (hsub (Or.inr Relation.ReflTransGen.refl))⟩
  induction c using Sym2.ind with
  | _ l1 l2 =>
    rw [satClause2_mk]
    by_cases h1 : evalLit σ l1 = true
    · exact Or.inl h1
    · right
      have hv1 : l1.1 ∈ vars2 φ := mem_vars2.mpr ⟨s(l1, l2), hc, l1, by simp, rfl⟩
      have hnl1 : negLit l1 ∈ T := by
        rcases l1 with ⟨v, b⟩
        rcases hcov v hv1 with ht | hf
        · cases b
          · simpa [negLit] using ht
          · exact absurd (hTtrue (v, true) ht) h1
        · cases b
          · exact absurd (hTtrue (v, false) hf) h1
          · simpa [negLit] using hf
      have he : Edge2 φ (negLit l1) l2 := by simpa [Edge2] using hc
      exact hTtrue l2 (hclosed _ _ hnl1 he)

/-! ### 4. Step 1: Minimality Preprocessing (`n ≥ 2`) -/

def IsMinimal2 (X : Finset Var) (φ : Formula2) : Prop :=
  IsGenPEnc2 X φ ∧ ∀ φ' : Formula2, IsGenPEnc2 X φ' → φ.card ≤ φ'.card

theorem minimizer_isMinimal2 {n : ℕ} {X : Finset Var} {φ : Formula2}
    (hX : X.card = n) (hφ : IsGenPEnc2 X φ) (hcard : φ.card = P2 n) : IsMinimal2 X φ :=
  ⟨hφ, fun _ h' => hcard ▸ P2_le hX h'⟩

theorem minimal_no_taut {X : Finset Var} {φ : Formula2} (hmin : IsMinimal2 X φ) (l : Lit) :
    s(l, negLit l) ∉ φ := by
  intro hmem
  have hiff : ∀ σ, Sat2 σ (φ.erase s(l, negLit l)) ↔ Sat2 σ φ := by
    intro σ; constructor
    · intro h c hc
      by_cases hce : c = s(l, negLit l)
      · subst hce; rw [satClause2_mk]
        cases h : evalLit σ l
        · exact Or.inr (by rw [evalLit_neg, h]; rfl)
        · exact Or.inl rfl
      · exact h c (Finset.mem_erase.mpr ⟨hce, hc⟩)
    · intro h c hc; exact h c (Finset.mem_of_mem_erase hc)
  have hgen : IsGenPEnc2 X (φ.erase s(l, negLit l)) :=
    ⟨fun x hx => let ⟨σ, hσ, hxT⟩ := hmin.1.1 x hx; ⟨σ, (hiff σ).mpr hσ, hxT⟩,
     fun x hx y hy hxy σ hσ => hmin.1.2 x hx y hy hxy σ ((hiff σ).mp hσ)⟩
  have hlt : (φ.erase s(l, negLit l)).card < φ.card := Finset.card_erase_lt_of_mem hmem
  exact absurd (hmin.2 _ hgen) (by omega)

theorem minimal_no_forced {X : Finset Var} {φ : Formula2} (hmin : IsMinimal2 X φ)
    (hn : 2 ≤ X.card) (l : Lit) : ∃ σ : Var → Bool, Sat2 σ φ ∧ evalLit σ l = false := by
  classical
  by_contra hforced
  have hF : ∀ σ, Sat2 σ φ → evalLit σ l = true := by
    intro σ hσ; cases hv : evalLit σ l
    · exact absurd ⟨σ, hσ, hv⟩ hforced
    · rfl
  by_cases hlX : l.1 ∈ X
  · cases lb : l.2
    · rcases hmin.1.1 l.1 hlX with ⟨σ, hσ, hT⟩
      have := hF σ hσ; simp [lb, hT] at this
    · rcases Finset.exists_mem_ne (by omega : 1 < X.card) l.1 with ⟨y, hyX, hyl⟩
      rcases hmin.1.1 y hyX with ⟨σ, hσ, hyT⟩
      have hdisj := hmin.1.2 y hyX l.1 hlX hyl σ hσ
      have hlF : σ l.1 = false := hdisj.resolve_left (by simp [hyT])
      have := hF σ hσ; simp [lb, hlF] at this
  · have hneX : X.Nonempty := Finset.card_pos.mp (by omega)
    rcases hneX with ⟨x0, hx0⟩
    rcases hmin.1.1 x0 hx0 with ⟨σ0, hσ0, _⟩
    have hocc : ∃ c ∈ φ, l ∈ c := by
      by_contra hno; push Not at hno
      let σ1 : Var → Bool := Function.update σ0 l.1 (!l.2)
      have hSat1 : Sat2 σ1 φ := by
        intro c hc
        rcases hσ0 c hc with ⟨u, hu, huT⟩
        refine ⟨u, hu, ?_⟩
        by_cases huv : u.1 = l.1
        · have hunl : u = negLit l := by
            rcases u with ⟨vu, bu⟩; rcases l with ⟨vl, bl⟩
            simp only at huv; subst huv
            by_cases hb : bu = bl
            · subst hb; exact absurd hu (hno c hc)
            · simp [negLit]; revert hb; cases bu <;> cases bl <;> decide
          subst hunl; simp [σ1]
        · have hupd : σ1 u.1 = σ0 u.1 := Function.update_of_ne huv _ _
          rw [evalLit_eq_true, hupd]; exact evalLit_eq_true.mp huT
      have := hF σ1 hSat1; simp [σ1] at this
    let φrem : Formula2 := φ.filter (fun c => l ∉ c)
    let φ' : Formula2 := φrem.image (fun (c : Clause2) =>
      if h : negLit l ∈ c then s(h.other, h.other) else c)
    have hlt : φ'.card < φ.card := by
      have hsub : φrem ⊂ φ := by
        refine Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ?_
        rcases hocc with ⟨c, hc, hlc⟩
        exact ⟨c, hc, by simp [hlc]⟩
      exact Finset.card_image_le.trans_lt (Finset.card_lt_card hsub)
    have hSatF : ∀ σ, Sat2 σ φ → Sat2 σ φ' := by
      intro σ hσ c' hc'
      rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
      have hcφ : c ∈ φ := (Finset.mem_filter.mp hc).1
      split_ifs with hnl
      · have hspec : s(negLit l, hnl.other) = c := Sym2.other_spec hnl
        have hcs : SatClause2 σ s(negLit l, hnl.other) := hspec.symm ▸ hσ c hcφ
        rw [satClause2_mk, evalLit_neg, hF σ hσ] at hcs
        have ho : evalLit σ hnl.other = true := hcs.resolve_left (by decide)
        exact (satClause2_mk).mpr (Or.inl ho)
      · exact hσ c hcφ
    have hBack : ∀ σ, Sat2 σ φ' → Sat2 (Function.update σ l.1 l.2) φ := by
      intro σ hσ c hc
      by_cases hlc : l ∈ c
      · exact ⟨l, hlc, by simp⟩
      · have hcrem : c ∈ φrem := Finset.mem_filter.mpr ⟨hc, hlc⟩
        by_cases hnl : negLit l ∈ c
        · have hm' : s(hnl.other, hnl.other) ∈ φ' :=
            Finset.mem_image.mpr ⟨c, hcrem, by split_ifs; rfl⟩
          have hoT : evalLit σ hnl.other = true := by
            have := (satClause2_mk).mp (hσ _ hm'); exact this.elim id id
          have hne_var : hnl.other.1 ≠ l.1 := by
            intro hv
            have hcases : hnl.other = l ∨ hnl.other = negLit l := by
              cases ho : hnl.other with | mk v b =>
                cases l with | mk v' b' =>
                  simp only [ho] at hv; subst hv; cases b <;> cases b' <;> simp
            rcases hcases with heq | heq
            · exact hlc (heq ▸ Sym2.other_mem hnl)
            · have hunit : c = s(negLit l, negLit l) := by
                rw [← Sym2.other_spec hnl, heq]
              have h0 := (satClause2_mk).mp (hunit ▸ hσ0 c hc)
              have h0n : evalLit σ0 (negLit l) = true := h0.elim id id
              rw [evalLit_neg, hF σ0 hσ0] at h0n; simp at h0n
          refine ⟨hnl.other, Sym2.other_mem hnl, ?_⟩
          rw [evalLit_eq_true]; simp only [Function.update_of_ne hne_var]
          exact evalLit_eq_true.mp hoT
        · have hm' : c ∈ φ' := Finset.mem_image.mpr ⟨c, hcrem, by split_ifs; rfl⟩
          rcases hσ c hm' with ⟨u, hu, huT⟩
          have huv : u.1 ≠ l.1 := by
            intro hv
            cases u with | mk v b => cases l with | mk v' b' =>
              simp only at hv; subst hv; cases b <;> cases b' <;> simp_all
          refine ⟨u, hu, ?_⟩
          rw [evalLit_eq_true]; simp only [Function.update_of_ne huv]
          exact evalLit_eq_true.mp huT
    have hgen' : IsGenPEnc2 X φ' := by
      refine ⟨fun x hx => let ⟨σ, hσ, hxT⟩ := hmin.1.1 x hx; ⟨σ, hSatF σ hσ, hxT⟩,
        fun x hx y hy hxy σ hσ => ?_⟩
      have hσ' := hBack σ hσ
      have hres := hmin.1.2 x hx y hy hxy _ hσ'
      have hxe : x ≠ l.1 := fun h => hlX (h ▸ hx)
      have hye : y ≠ l.1 := fun h => hlX (h ▸ hy)
      simpa [Function.update_of_ne hxe, Function.update_of_ne hye] using hres
    exact absurd (hmin.2 φ' hgen') (by omega)

theorem minimal_no_unit {X : Finset Var} {φ : Formula2} (hmin : IsMinimal2 X φ)
    (hn : 2 ≤ X.card) (l : Lit) : s(l, l) ∉ φ := by
  intro hmem
  rcases minimal_no_forced hmin hn l with ⟨σ, hσ, hlF⟩
  have := (satClause2_mk).mp (hσ _ hmem); simp [hlF] at this

theorem minimal_no_reach_neg {X : Finset Var} {φ : Formula2} (hmin : IsMinimal2 X φ)
    (hn : 2 ≤ X.card) (l : Lit) : ¬ Reach2 φ l (negLit l) := by
  intro hr
  rcases minimal_no_forced hmin hn (negLit l) with ⟨σ, hσ, hnlF⟩
  have hlT : evalLit σ l = true := by rw [evalLit_neg] at hnlF; cases h : evalLit σ l <;> simp_all
  have h1 := reach2_sound hr hσ hlT
  rw [hnlF] at h1; exact Bool.noConfusion h1

theorem minimal_reach_inputs {X : Finset Var} {φ : Formula2} (hmin : IsMinimal2 X φ)
    (hn : 2 ≤ X.card) {x y : Var} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    Reach2 φ (x, true) (y, false) := by
  by_contra hnr
  rcases two_sat_complete (minimal_no_reach_neg hmin hn) (a := (x, true)) (b := (y, true))
    (by simpa using hnr) with ⟨σ, hσ, hxT, hyT⟩
  have hdisj := hmin.1.2 x hx y hy hxy σ hσ
  simp at hxT hyT; simp [hxT, hyT] at hdisj

inductive Path2 (φ : Formula2) : ℕ → Lit → Lit → Prop
  | zero (l : Lit) : Path2 φ 0 l l
  | step {k : ℕ} {u v w : Lit} : Edge2 φ u v → Path2 φ k v w → Path2 φ (k + 1) u w

theorem reach2_iff_path2 {φ : Formula2} {u v : Lit} :
    Reach2 φ u v ↔ ∃ k, Path2 φ k u v := by
  constructor
  · intro h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, Path2.zero _⟩
    | head he _ ih => rcases ih with ⟨k, hp⟩; exact ⟨k + 1, Path2.step he hp⟩
  · rintro ⟨k, hp⟩; induction hp with
    | zero => exact Relation.ReflTransGen.refl
    | step he _ ih => exact Relation.ReflTransGen.head he ih

theorem path2_snoc {φ : Formula2} {k : ℕ} {u v w : Lit}
    (hp : Path2 φ k u v) (he : Edge2 φ v w) : Path2 φ (k + 1) u w := by
  induction hp with
  | zero => exact Path2.step he (Path2.zero _)
  | step h1 _ ih => exact Path2.step h1 (ih he)

theorem minimal_no_pos_input {X : Finset Var} {φ : Formula2} (hmin : IsMinimal2 X φ)
    (hn : 2 ≤ X.card) : ∀ c ∈ φ, ∀ x ∈ X, (x, true) ∉ c := by
  classical
  let φ' : Formula2 := φ.filter (fun c => ∀ x ∈ X, (x, true) ∉ c)
  have hsub : φ' ⊆ φ := Finset.filter_subset _ _
  have hgen' : IsGenPEnc2 X φ' := by
    refine ⟨fun x hx => let ⟨σ, hσ, hxT⟩ := hmin.1.1 x hx; ⟨σ, fun c hc => hσ c (hsub hc), hxT⟩,
      fun x hx y hy hxy σ hσ => ?_⟩
    have hex : ∃ k, Path2 φ k (x, true) (y, false) :=
      reach2_iff_path2.mp (minimal_reach_inputs hmin hn hx hy hxy)
    let k0 := Nat.find hex
    have hk0 : Path2 φ k0 (x, true) (y, false) := Nat.find_spec hex
    have hmink : ∀ m < k0, ¬ Path2 φ m (x, true) (y, false) := fun m hm => Nat.find_min hex hm
    have hlift : ∀ {k j u}, j + k = k0 → Path2 φ j (x, true) u → Path2 φ k u (y, false) →
        Reach2 φ' u (y, false) := by
      intro k
      induction k with
      | zero => intro _ _ _ _ hp; cases hp; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro j u hjk hju hp
        cases hp with
        | step he hp' =>
          rename_i v
          have hno_u : ∀ z ∈ X, negLit u ≠ (z, true) := by
            intro z hz hu_eq
            have hu : u = (z, false) := by
              have := congrArg negLit hu_eq; simpa using this
            subst hu
            by_cases hzy : z = y
            · subst hzy; exact hmink j (by omega) hju
            · have hr1 : Reach2 φ (z, false) (y, false) :=
                reach2_iff_path2.mpr ⟨k + 1, Path2.step he hp'⟩
              have hr2 : Reach2 φ (y, true) (z, true) := by simpa using reach2_contrapos hr1
              have hr3 : Reach2 φ (z, true) (y, false) := minimal_reach_inputs hmin hn hz hy hzy
              exact minimal_no_reach_neg hmin hn (y, true) (hr2.trans hr3)
          have hno_v : ∀ z ∈ X, v ≠ (z, true) := by
            rintro z hz rfl
            by_cases hzx : z = x
            · subst hzx; exact hmink k (by omega) hp'
            · have hr1 : Reach2 φ (x, true) (z, true) :=
                reach2_iff_path2.mpr ⟨j + 1, path2_snoc hju he⟩
              have hr2 : Reach2 φ (z, true) (x, false) := minimal_reach_inputs hmin hn hz hx hzx
              exact minimal_no_reach_neg hmin hn (x, true) (hr1.trans hr2)
          have he' : Edge2 φ' u v := by
            refine Finset.mem_filter.mpr ⟨he, fun z hz hmem => ?_⟩
            rcases Sym2.mem_iff.mp hmem with h1 | h2
            · exact hno_u z hz h1.symm
            · exact hno_v z hz h2.symm
          exact Relation.ReflTransGen.head he' (ih (by omega) (path2_snoc hju he) hp')
    have hr' : Reach2 φ' (x, true) (y, false) := hlift (by omega) (Path2.zero _) hk0
    cases hxB : σ x
    · exact Or.inl rfl
    · right
      have hyF := reach2_sound hr' hσ (by simp [hxB])
      simpa using hyF
  have heq : φ' = φ := Finset.eq_of_subset_of_card_le hsub (hmin.2 φ' hgen')
  intro c hc
  exact (Finset.mem_filter.mp (heq.symm ▸ hc)).2

/-! ### 5. Classical Bijunctive Majority-Closure Corollary (T. J. Schaefer, STOC 1978: `no_two_cnf_atMostK`) -/

def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

private theorem maj3_evalLit (σ1 σ2 σ3 : Var → Bool) (l : Lit) :
    evalLit (fun v => maj3 (σ1 v) (σ2 v) (σ3 v)) l =
      maj3 (evalLit σ1 l) (evalLit σ2 l) (evalLit σ3 l) := by
  cases l with | mk v b =>
    simp only [evalLit, maj3]
    cases σ1 v <;> cases σ2 v <;> cases σ3 v <;> cases b <;> rfl

private theorem maj3_or {a1 b1 a2 b2 a3 b3 : Bool}
    (h1 : a1 = true ∨ b1 = true) (h2 : a2 = true ∨ b2 = true) (h3 : a3 = true ∨ b3 = true) :
    maj3 a1 a2 a3 = true ∨ maj3 b1 b2 b3 = true := by
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all [maj3]

theorem sat2_maj3 {φ : Formula2} {σ1 σ2 σ3 : Var → Bool}
    (h1 : Sat2 σ1 φ) (h2 : Sat2 σ2 φ) (h3 : Sat2 σ3 φ) :
    Sat2 (fun v => maj3 (σ1 v) (σ2 v) (σ3 v)) φ := by
  intro c hc
  induction c using Sym2.ind with
  | _ l1 l2 =>
    rw [satClause2_mk, maj3_evalLit, maj3_evalLit]
    exact maj3_or ((satClause2_mk).mp (h1 _ hc)) ((satClause2_mk).mp (h2 _ hc))
      ((satClause2_mk).mp (h3 _ hc))

theorem no_two_cnf_atMostK_formula2 {X : Finset Var} {k : ℕ} (hk : 2 ≤ k) (hkn : k < X.card)
    (φ : Formula2) : ¬ IsEnc2 (AtMostK X k) X φ := by
  classical
  intro henc
  have h3 : 3 ≤ X.card := by omega
  rcases Finset.exists_subset_card_eq h3 with ⟨T, hTX, hTcard⟩
  rcases Finset.card_eq_three.mp hTcard with ⟨x0, x1, x2, h01, h02, h12, rfl⟩
  have hrem : k - 2 ≤ (X \ {x0, x1, x2}).card := by
    rw [Finset.card_sdiff_of_subset hTX, hTcard]; omega
  rcases Finset.exists_subset_card_eq hrem with ⟨S, hSX, hScard⟩
  have hdisj : Disjoint S ({x0, x1, x2} : Finset Var) :=
    Finset.disjoint_of_subset_left hSX disjoint_sdiff_self_left
  have mkExt : ∀ (a b : Var), a ∈ ({x0, x1, x2} : Finset Var) → b ∈ ({x0, x1, x2} : Finset Var) →
      ∃ σ : Var → Bool, (∀ v ∈ X, σ v = decide (v ∈ S ∪ {a, b})) ∧ Sat2 σ φ := by
    intro a b ha hb
    refine (henc (fun v => decide (v ∈ S ∪ {a, b}))).mp ?_
    have hsub : X.filter (fun v => decide (v ∈ S ∪ {a, b}) = true) ⊆ S ∪ {a, b} := by
      intro v hv; simpa using (Finset.mem_filter.mp hv).2
    calc (X.filter _).card ≤ (S ∪ {a, b}).card := Finset.card_le_card hsub
      _ ≤ S.card + ({a, b} : Finset Var).card := Finset.card_union_le _ _
      _ ≤ (k - 2) + 2 := Nat.add_le_add (by omega) Finset.card_le_two
      _ = k := by omega
  rcases mkExt x0 x1 (by simp) (by simp) with ⟨σ1, hEq1, hSat1⟩
  rcases mkExt x0 x2 (by simp) (by simp) with ⟨σ2, hEq2, hSat2⟩
  rcases mkExt x1 x2 (by simp) (by simp) with ⟨σ3, hEq3, hSat3⟩
  let σm : Var → Bool := fun v => maj3 (σ1 v) (σ2 v) (σ3 v)
  have hamo : AtMostK X k σm := (henc σm).mpr ⟨σm, fun _ _ => rfl, sat2_maj3 hSat1 hSat2 hSat3⟩
  have hsubU : S ∪ {x0, x1, x2} ⊆ X.filter (fun v => σm v = true) := by
    intro v hv
    have hvX : v ∈ X := by
      rcases Finset.mem_union.mp hv with hvS | hvT
      · exact (Finset.mem_sdiff.mp (hSX hvS)).1
      · exact hTX hvT
    refine Finset.mem_filter.mpr ⟨hvX, ?_⟩
    simp only [σm, hEq1 v hvX, hEq2 v hvX, hEq3 v hvX]
    rcases Finset.mem_union.mp hv with hvS | hvT
    · simp [hvS, maj3]
    · simp only [mem_insert, mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl <;> simp [maj3]
  have hbig : k + 1 ≤ (X.filter (fun v => σm v = true)).card := by
    calc k + 1 = S.card + ({x0, x1, x2} : Finset Var).card := by rw [hScard, hTcard]; omega
      _ = (S ∪ {x0, x1, x2}).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ _ := Finset.card_le_card hsubU
  exact absurd (hbig.trans hamo) (by omega)

theorem no_two_cnf_atMostK {X : Finset Var} {k : ℕ} (hk : 2 ≤ k) (hkn : k < X.card)
    (φ : CNF) (hw : ∀ c ∈ φ, c.card ≤ 2) : ¬ IsEnc (AtMostK X k) X φ := by
  intro henc
  have hsat0 : AtMostK X k (fun _ => false) := by simp [AtMostK]
  rcases (henc _).mp hsat0 with ⟨σ0, _, hσ0⟩
  have hne : ∅ ∉ φ := fun h0 => by rcases hσ0 ∅ h0 with ⟨l, hl, _⟩; simp at hl
  rcases cnf2_to_formula2 hne hw with ⟨φ', _, hiff⟩
  refine no_two_cnf_atMostK_formula2 hk hkn φ' (fun τ => ?_)
  rw [henc τ]
  exact ⟨fun ⟨σ, he, hs⟩ => ⟨σ, he, (hiff σ).mpr hs⟩, fun ⟨σ, he, hs⟩ => ⟨σ, he, (hiff σ).mp hs⟩⟩

end TwoCnfAmo

