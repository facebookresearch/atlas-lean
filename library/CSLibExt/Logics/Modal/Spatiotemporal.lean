/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.Syntax
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Topology.Defs.Basic
public import MathlibExt.Order.StrictTotalOrder

/-!
# Topological temporal models and PTL × S4u

A spatial variable takes a set of points as its value at each time. A term
can use interior and temporal operators while still denoting a set. A formula
is true or false at a time: its basic test asserts that a term covers the
whole space. Time is a strict total order. Both levels use the same strict
until and since, with the intermediate condition tested on an open interval.

The unary modalities are explicit in the surface syntax so the sublanguage
predicates recognize the original restrictions on primitives. Next and previous
use immediate successors and predecessors, if present. The journal formulates
the finite-state assumption using every term; the survey uses only variables.
The two formulations are equivalent.

## Sources

- Gabelaia, Kontchakov, Kurucz, Wolter and Zakharyaschev,
  *Combining spatial and temporal logics: expressiveness vs. complexity*,
  [JAIR 23 (2005), §§3.1–3.2](https://doi.org/10.1613/jair.1537).
- Kontchakov, Kurucz, Wolter and Zakharyaschev, *Spatial logic + temporal logic = ?*,
  [Handbook of Spatial Logics (2007), §6.1](https://doi.org/10.1007/978-1-4020-5587-4_9).

No expressiveness, decidability, or complexity result is asserted here.
-/

@[expose] public section

namespace Cslib.Modal.Spatiotemporal

open MathlibExt.Order (StrictTotalOrder)

universe u v w

/-- A flow is a nonempty type with an explicitly given strict total order. -/
structure Flow (Time : Type v) where
  nonempty : Nonempty Time
  order : StrictTotalOrder Time

namespace Flow

variable {Time : Type v}

/-- Use the strict relation of a nonempty Mathlib linear order as a flow. -/
def ofLinearOrder (Time : Type v) [Nonempty Time] [LinearOrder Time] : Flow Time where
  nonempty := inferInstance
  order := ⟨(· < ·), lt_irrefl, lt_trans, fun h => lt_or_gt_of_ne h⟩

/-- `later` is the immediate successor of `earlier`; these are ordered distinct times. -/
def Adjacent (F : Flow Time) (earlier later : Time) : Prop :=
  F.order.lt earlier later ∧ ¬ ∃ between, F.order.lt earlier between ∧ F.order.lt between later

/-- There is at most one immediate successor at a time. -/
theorem Adjacent.right_unique {F : Flow Time} {t a b : Time}
    (ha : F.Adjacent t a) (hb : F.Adjacent t b) : a = b := by
  classical
  by_contra h
  rcases F.order.total h with hab | hba
  · exact hb.2 ⟨a, ha.1, hab⟩
  · exact ha.2 ⟨b, hb.1, hba⟩

/-- On natural time, next advances exactly one step. -/
theorem adjacent_nat_iff (t s : ℕ) : (ofLinearOrder ℕ).Adjacent t s ↔ s = t + 1 := by
  change (t < s ∧ ¬ ∃ i, t < i ∧ i < s) ↔ s = t + 1
  constructor
  · rintro ⟨hts, hgap⟩
    by_contra h
    exact hgap ⟨t + 1, by omega, by omega⟩
  · rintro rfl
    exact ⟨by omega, fun ⟨i, hti, his⟩ => by omega⟩

end Flow

/-- Derived unary temporal modalities, named as surface operators. -/
inductive Unary where
  | next | previous | alwaysFuture | alwaysPast | eventuallyFuture | eventuallyPast
  deriving DecidableEq

/-- The two primitive binary operators. -/
inductive Binary where
  | until | since
  deriving DecidableEq

namespace Unary

/-- Next/previous require adjacency. Boxes and diamonds quantify over strict future or past. -/
def holds {Time : Type v} (op : Unary) (F : Flow Time) (p : Time → Prop) (t : Time) : Prop :=
  match op with
  | .next => ∃ s, F.Adjacent t s ∧ p s
  | .previous => ∃ s, F.Adjacent s t ∧ p s
  | .alwaysFuture => ∀ s, F.order.lt t s → p s
  | .alwaysPast => ∀ s, F.order.lt s t → p s
  | .eventuallyFuture => ∃ s, F.order.lt t s ∧ p s
  | .eventuallyPast => ∃ s, F.order.lt s t ∧ p s

end Unary

namespace Binary

/-- The right operand holds at a strict witness, the left strictly between now and the witness. -/
def holds {Time : Type v} (op : Binary) (F : Flow Time) (p q : Time → Prop) (t : Time) : Prop :=
  match op with
  | .until => ∃ s, F.order.lt t s ∧ q s ∧ ∀ i, F.order.lt t i → F.order.lt i s → p i
  | .since => ∃ s, F.order.lt s t ∧ q s ∧ ∀ i, F.order.lt s i → F.order.lt i t → p i

end Binary

/-- Spatio-temporal terms denote regions, not propositions. -/
inductive Term (Atom : Type u) where
  | atom : Atom → Term Atom
  | compl : Term Atom → Term Atom
  | inter : Term Atom → Term Atom → Term Atom
  | interior : Term Atom → Term Atom
  | unary : Unary → Term Atom → Term Atom
  | binary : Binary → Term Atom → Term Atom → Term Atom

/-- The universal spatial modality turns a term into a proposition about the current time. -/
inductive Formula (Atom : Type u) where
  | everywhere : Term Atom → Formula Atom
  | neg : Formula Atom → Formula Atom
  | conj : Formula Atom → Formula Atom → Formula Atom
  | unary : Unary → Formula Atom → Formula Atom
  | binary : Binary → Formula Atom → Formula Atom → Formula Atom

namespace Formula

variable {Atom : Type u}

/-- A disjunction expressed using the Boolean basis. -/
def disj (φ ψ : Formula Atom) : Formula Atom := .neg (.conj (.neg φ) (.neg ψ))

/-- Propositional truth, expressed with an arbitrary spatial term. -/
def truth (τ : Term Atom) : Formula Atom := disj (.everywhere τ) (.neg (.everywhere τ))

/-- Embed the stock future LTL syntax with spatial tests as atoms.

CSLib's until admits a witness at the current time and requires the left operand at the current
point for a later witness. The translation makes both cases explicit rather than identifying it
with the paper's strict until. A supplied term provides the Boolean expression for `top`. -/
def ofLTL (truthTerm : Term Atom) : Cslib.LTL.Formula (Term Atom) → Formula Atom
  | .atom τ => .everywhere τ
  | .top => truth truthTerm
  | .not φ => .neg (ofLTL truthTerm φ)
  | .and φ ψ => .conj (ofLTL truthTerm φ) (ofLTL truthTerm ψ)
  | .next φ => .unary .next (ofLTL truthTerm φ)
  | .until φ ψ =>
    let φ' := ofLTL truthTerm φ
    let ψ' := ofLTL truthTerm ψ
    disj ψ' (.conj φ' (.binary .until φ' ψ'))

end Formula

/-- The four named sublanguages of the full PTL × S4u surface language. -/
inductive Fragment where
  | nextTerms | boxes | future | futureBoxes
  deriving DecidableEq

namespace Fragment

/-- Allowed unary primitives. `term` is true for a spatial term, false for a formula. -/
def allowsUnary (f : Fragment) (term : Bool) (op : Unary) : Prop :=
  match f with
  | .nextTerms => term = false ∨ op = .next
  | .boxes => op = .alwaysFuture ∨ op = .alwaysPast
  | .future => op = .next ∨ op = .alwaysFuture ∨ op = .eventuallyFuture
  | .futureBoxes => op = .alwaysFuture ∨ op = .eventuallyFuture

/-- Allowed binary primitives. Neither box fragment admits until or since as primitives. -/
def allowsBinary (f : Fragment) (term : Bool) (op : Binary) : Prop :=
  match f with
  | .nextTerms => term = false
  | .boxes | .futureBoxes => False
  | .future => op = .until

end Fragment

/-- Membership of a term in one of the named sublanguages. -/
def Term.InFragment {Atom : Type u} (f : Fragment) : Term Atom → Prop
  | .atom _ => True
  | .compl τ | .interior τ => τ.InFragment f
  | .inter τ σ => τ.InFragment f ∧ σ.InFragment f
  | .unary op τ => f.allowsUnary true op ∧ τ.InFragment f
  | .binary op τ σ => f.allowsBinary true op ∧ τ.InFragment f ∧ σ.InFragment f

/-- The formula's temporal operations and every embedded term must belong to the fragment. -/
def Formula.InFragment {Atom : Type u} (f : Fragment) : Formula Atom → Prop
  | .everywhere τ => τ.InFragment f
  | .neg φ => φ.InFragment f
  | .conj φ ψ => φ.InFragment f ∧ ψ.InFragment f
  | .unary op φ => f.allowsUnary false op ∧ φ.InFragment f
  | .binary op φ ψ => f.allowsBinary false op ∧ φ.InFragment f ∧ ψ.InFragment f

/-- A topological temporal model on an explicit flow and a nonempty topological space. -/
structure Model (Atom : Type u) (Time : Type v) (Space : Type w) [TopologicalSpace Space] where
  flow : Flow Time
  nonemptySpace : Nonempty Space
  valuation : Atom → Time → Set Space

namespace Model

variable {Atom : Type u} {Time : Type v} {Space : Type w} [TopologicalSpace Space]

/-- Evaluation of a term. Under temporal operators the spatial point is fixed across times. -/
def region (M : Model Atom Time Space) : Term Atom → Time → Set Space
  | .atom a, t => M.valuation a t
  | .compl τ, t => (M.region τ t)ᶜ
  | .inter τ σ, t => M.region τ t ∩ M.region σ t
  | .interior τ, t => _root_.interior (M.region τ t)
  | .unary op τ, t => {x | op.holds M.flow (fun s => x ∈ M.region τ s) t}
  | .binary op τ σ, t =>
    {x | op.holds M.flow (fun s => x ∈ M.region τ s) (fun s => x ∈ M.region σ s) t}

/-- Formula truth at a time is global over space, with temporal operators acting on truth values. -/
def satisfies (M : Model Atom Time Space) : Formula Atom → Time → Prop
  | .everywhere τ, t => M.region τ t = Set.univ
  | .neg φ, t => ¬ M.satisfies φ t
  | .conj φ ψ, t => M.satisfies φ t ∧ M.satisfies ψ t
  | .unary op φ, t => op.holds M.flow (M.satisfies φ) t
  | .binary op φ ψ, t => op.holds M.flow (M.satisfies φ) (M.satisfies ψ) t

/-- A term covers the entire space precisely when it contains every spatial point. -/
theorem satisfies_everywhere_iff (M : Model Atom Time Space) (τ : Term Atom) (t : Time) :
    M.satisfies (.everywhere τ) t ↔ ∀ x, x ∈ M.region τ t := by
  change M.region τ t = Set.univ ↔ _
  rw [Set.eq_univ_iff_forall]

/-- The satisfaction clause for LTL until, whose witness may be the current point. -/
theorem satisfies_ofLTL_until (M : Model Atom Time Space) (τ : Term Atom)
    (φ ψ : Cslib.LTL.Formula (Term Atom)) (t : Time) :
    M.satisfies (Formula.ofLTL τ (.until φ ψ)) t ↔
      M.satisfies (Formula.ofLTL τ ψ) t ∨
        (M.satisfies (Formula.ofLTL τ φ) t ∧
          ∃ s, M.flow.order.lt t s ∧ M.satisfies (Formula.ofLTL τ ψ) s ∧
            ∀ i, M.flow.order.lt t i → M.flow.order.lt i s →
              M.satisfies (Formula.ofLTL τ φ) i) := by
  classical
  simp only [Formula.ofLTL, Formula.disj, satisfies, Binary.holds, not_and_or, not_or, not_not]

/-- The journal's finite state assumption: each term takes finitely many distinct values. -/
def FiniteState (M : Model Atom Time Space) : Prop := ∀ τ, (Set.range (M.region τ)).Finite

/-- The survey's finite state assumption only quantifies over spatial variables. -/
def FiniteVariableState (M : Model Atom Time Space) : Prop :=
  ∀ a, (Set.range (M.valuation a)).Finite

/-- The journal assumption implies the variable assumption by the atomic term clause. -/
theorem FiniteState.finiteVariableState {M : Model Atom Time Space} (h : M.FiniteState) :
    M.FiniteVariableState := fun a => h (.atom a)

omit [TopologicalSpace Space] in
/-- If membership depends only on the pattern in a finite family of sets, the range is finite. -/
private theorem finite_range_of_agreement (𝒜 : Set (Set Space)) (h𝒜 : 𝒜.Finite)
    (f : Time → Set Space) (hsat : ∀ t x y, (∀ A ∈ 𝒜, x ∈ A ↔ y ∈ A) → (x ∈ f t ↔ y ∈ f t)) :
    (Set.range f).Finite := by
  classical
  let T : Space → Set (Set Space) := fun x => {A | A ∈ 𝒜 ∧ x ∈ A}
  refine (h𝒜.powerset.powerset.image (fun Q => T ⁻¹' Q)).subset ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨T '' f t ∩ 𝒜.powerset, fun _ hS => hS.2, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, _⟩
    refine (hsat t y x fun A hA => ?_).1 hy
    have := Set.ext_iff.mp hyx A
    simpa [T, hA] using this
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, fun A hA => hA.1⟩

/-- Finitely many values for each variable imply finitely many values for each term.

The temporal clauses depend only on a point's membership in the finitely many regions taken
by the operand terms, as that point is held fixed throughout the evaluation. -/
theorem FiniteVariableState.finiteState {M : Model Atom Time Space} (h : M.FiniteVariableState) :
    M.FiniteState := by
  intro τ
  induction τ with
  | atom a => exact h a
  | compl τ ih =>
    exact (ih.image compl).subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩)
  | interior τ ih =>
    exact (ih.image interior).subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩)
  | inter τ σ ih₁ ih₂ =>
    refine finite_range_of_agreement _ (ih₁.union ih₂) _ fun t x y hxy => ?_
    change x ∈ M.region τ t ∧ x ∈ M.region σ t ↔ y ∈ M.region τ t ∧ y ∈ M.region σ t
    rw [hxy _ (Or.inl ⟨t, rfl⟩), hxy _ (Or.inr ⟨t, rfl⟩)]
  | unary op τ ih =>
    refine finite_range_of_agreement _ ih _ fun t x y hxy => ?_
    have e : (fun s => x ∈ M.region τ s) = fun s => y ∈ M.region τ s :=
      funext fun s => propext (hxy _ ⟨s, rfl⟩)
    change op.holds M.flow (fun s => x ∈ M.region τ s) t ↔
      op.holds M.flow (fun s => y ∈ M.region τ s) t
    rw [e]
  | binary op τ σ ih₁ ih₂ =>
    refine finite_range_of_agreement _ (ih₁.union ih₂) _ fun t x y hxy => ?_
    have e₁ : (fun s => x ∈ M.region τ s) = fun s => y ∈ M.region τ s :=
      funext fun s => propext (hxy _ (Or.inl ⟨s, rfl⟩))
    have e₂ : (fun s => x ∈ M.region σ s) = fun s => y ∈ M.region σ s :=
      funext fun s => propext (hxy _ (Or.inr ⟨s, rfl⟩))
    change op.holds M.flow (fun s => x ∈ M.region τ s) (fun s => x ∈ M.region σ s) t ↔
      op.holds M.flow (fun s => y ∈ M.region τ s) (fun s => y ∈ M.region σ s) t
    rw [e₁, e₂]

/-- The journal and survey formulations of the finite-state assumption are equivalent. -/
theorem finiteVariableState_iff_finiteState (M : Model Atom Time Space) :
    M.FiniteVariableState ↔ M.FiniteState :=
  ⟨FiniteVariableState.finiteState, FiniteState.finiteVariableState⟩

/-- Every model on finite time satisfies the journal assumption. -/
theorem finiteState_of_finite_time (M : Model Atom Time Space) [Finite Time] : M.FiniteState := by
  intro τ
  rw [← Set.image_univ]
  exact Set.finite_univ.image (M.region τ)

end Model

/-- Truth at some moment of some topological temporal model.

The universes of time and space are independent of the universe of variables. -/
def Satisfiable {Atom : Type u} (φ : Formula Atom) : Prop :=
  ∃ (Time : Type v) (Space : Type w) (topology : TopologicalSpace Space)
    (M : @Model Atom Time Space topology) (t : Time), M.satisfies φ t

/-- Satisfiability over the natural-number flow, for example for the future sublanguage. -/
def NatSatisfiable {Atom : Type u} (φ : Formula Atom) : Prop :=
  ∃ (Space : Type w) (topology : TopologicalSpace Space)
    (M : @Model Atom ℕ Space topology) (t : ℕ),
      M.flow = Flow.ofLinearOrder ℕ ∧ M.satisfies φ t

end Cslib.Modal.Spatiotemporal
