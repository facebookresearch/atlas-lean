/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.WellFounded

/-!
# Reserve systems and cutoff equilibria

A reserve system allocates identical units among individuals through categories, each with its
number of reserved units and its priority order over the individuals and the empty outcome `none`
(`cutoffEquilibrium` bundles the notions). A matching complies with eligibility requirements, is
non-wasteful and respects priorities exactly when some cutoff vector supports it as a cutoff
equilibrium, provided every category has a reserved unit (`exists_cutoffEquilibrium_iff`).

## Implementation notes

A priority order is main's `MathlibExt.Order.StrictTotalOrder` on `Option I`, its relation read as
`above`. The definitions realize the wanted definition of Reserve systems and cutoff equilibria with
its signature and docstring unchanged; the namespace is this module's.

## References

* P. A. Pathak, T. Sönmez, M. U. Ünver and M. B. Yenmez, *Fair allocation of vaccines,
  ventilators and antiviral treatments: Leaving no ethical value behind in health care rationing*,
  Management Science 70(6) (2024), 3999–4036; numbering of arXiv:2008.00374v3 (the version read),
  Section 3 and Appendix C.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.ReserveSystems

open scoped BigOperators
open Finset

-- A priority order: a strict total order whose relation `above x y` reads "`x` is above `y`".
abbrev PriorityOrder (α : Type*) := MathlibExt.Order.StrictTotalOrder α

-- The relation of a priority order: `P.above x y` when `x` is above `y`.
def PriorityOrder.above {α : Type*} (P : PriorityOrder α) : α → α → Prop := P.lt

-- A reserve system: the number of units, the reserves and the categories' priority orders.
structure ReserveSystem (I C : Type*) [Fintype I] [Fintype C] where
  /-- The number of units. -/
  numUnits : ℕ
  /-- The number of units reserved for each category. -/
  reserve : C → ℕ
  reserve_sum : ∑ c, reserve c = numUnits
  /-- The priority order of each category, a strict total order on `Option I` (`none` stands for
  `∅`). -/
  priority : C → PriorityOrder (Option I)

-- The number of individuals the matching `μ` assigns to category `c`.
def assignedCount {I C : Type*} [Fintype I] [DecidableEq C]
    (μ : I → Option C) (c : C) : ℕ :=
  Fintype.card {i : I // μ i = some c}

-- `μ` respects the reserves: at most `r c` individuals per category.
def IsMatching {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (sys : ReserveSystem I C) (μ : I → Option C) : Prop :=
  ∀ c, assignedCount μ c ≤ sys.reserve c

-- `μ` assigns individuals only to categories they are eligible for.
def CompliesWithEligibility {I C : Type*} [Fintype I] [Fintype C]
    (sys : ReserveSystem I C) (μ : I → Option C) : Prop :=
  ∀ (i : I) (c : C), μ i = some c → (sys.priority c).above (some i) none

-- An unassigned eligible individual faces a full category.
def IsNonWasteful {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (sys : ReserveSystem I C) (μ : I → Option C) : Prop :=
  ∀ (i : I) (c : C), (sys.priority c).above (some i) none → μ i = none →
    assignedCount μ c = sys.reserve c

-- Every assignee of a category is above every unassigned individual in its priority order.
def RespectsPriorities {I C : Type*} [Fintype I] [Fintype C]
    (sys : ReserveSystem I C) (μ : I → Option C) : Prop :=
  ∀ (i i' : I) (c : C), μ i = some c → μ i' = none →
    (sys.priority c).above (some i) (some i')

-- Every cutoff is `none` or eligible.
def IsCutoffVector {I C : Type*} [Fintype I] [Fintype C]
    (sys : ReserveSystem I C) (f : C → Option I) : Prop :=
  ∀ c, f c = none ∨ (sys.priority c).above (f c) none

-- The categories whose cutoff individual `i` reaches.
def budgetSet {I C : Type*} [Fintype I] [Fintype C]
    (sys : ReserveSystem I C) (f : C → Option I) (i : I) : Set C :=
  {c | some i = f c ∨ (sys.priority c).above (some i) (f c)}

-- The four notions of a reserve system, bundled.
structure CutoffEquilibriumBundle (I C : Type*) where
  /-- Whether a matching complies with eligibility. -/
  compliesWithEligibility : (I → Option C) → Prop
  /-- Whether a matching is non-wasteful. -/
  isNonWasteful : (I → Option C) → Prop
  /-- Whether a matching respects priorities. -/
  respectsPriorities : (I → Option C) → Prop
  /-- Whether a cutoff vector and a matching form a cutoff equilibrium. -/
  isCutoffEquilibrium : (C → Option I) × (I → Option C) → Prop

/-- **Cutoff equilibria of reserve systems.** A reserve system has a finite set `I` of
individuals, `q` identical units and a finite set `C` of categories, with `r c` units
reserved for each category and `∑ c, r c = q`; each category carries a priority order,
a strict total order on `Option I` whose `above` relation is `≻`, with `none` as `∅`
and `x ⪰ y` rendered as `x = y ∨ above x y`. A matching `μ : I → Option C` sends at
most `r c` individuals to each category; it complies with eligibility when assignment
implies `i ≻ ∅`, is non-wasteful when every unassigned eligible individual faces a
filled category, and respects priorities when every assignee lies above every
unassigned individual. A cutoff vector `f : C → Option I` has `f c ⪰ ∅` at each
category, and the budget set of `i` at `f` is `{c : i ⪰ f c}`. A cutoff equilibrium
is a cutoff vector and matching with choice within the budget set (every category
assigned to `i` lies in the budget set, and a nonempty budget set forces assignment)
and market clearing (an unfilled category has cutoff `∅`). Assigned counts use
`Fintype.card`, so equality on `C` is decidable.

Source: P. A. Pathak, T. Sönmez, M. U. Ünver and M. B. Yenmez, "Fair allocation of
vaccines, ventilators and antiviral treatments: Leaving no ethical value behind in
health care rationing", Management Science (2024), Sections 3.1–3.4, Definitions 1–3
and the definition of a cutoff equilibrium, read in the authors' arXiv version
(ArXiv:2008.00374v3). https://doi.org/10.1287/mnsc.2022.00930 -/
def cutoffEquilibrium {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (sys : ReserveSystem I C) :
    { B : CutoffEquilibriumBundle I C //
      (∀ (μ : I → Option C), B.compliesWithEligibility μ ↔
        ∀ (i : I) (c : C), μ i = some c → (sys.priority c).above (some i) none) ∧
      (∀ (μ : I → Option C), B.isNonWasteful μ ↔
        ∀ (i : I) (c : C), (sys.priority c).above (some i) none → μ i = none →
          assignedCount μ c = sys.reserve c) ∧
      (∀ (μ : I → Option C), B.respectsPriorities μ ↔
        ∀ (i i' : I) (c : C), μ i = some c → μ i' = none →
          (sys.priority c).above (some i) (some i')) ∧
      (∀ (f : C → Option I) (μ : I → Option C),
        B.isCutoffEquilibrium (f, μ) ↔
          IsCutoffVector sys f ∧
          IsMatching sys μ ∧
          (∀ (i : I) (c : C), μ i = some c → c ∈ budgetSet sys f i) ∧
          (∀ i : I, budgetSet sys f i ≠ ∅ → ∃ c, μ i = some c ∧ c ∈ budgetSet sys f i) ∧
          (∀ c : C, assignedCount μ c < sys.reserve c → f c = none)) } :=
  ⟨{ compliesWithEligibility := CompliesWithEligibility sys
     isNonWasteful := IsNonWasteful sys
     respectsPriorities := RespectsPriorities sys
     isCutoffEquilibrium := fun p =>
       IsCutoffVector sys p.1 ∧ IsMatching sys p.2 ∧
         (∀ (i : I) (c : C), p.2 i = some c → c ∈ budgetSet sys p.1 i) ∧
         (∀ i : I, budgetSet sys p.1 i ≠ ∅ → ∃ c, p.2 i = some c ∧ c ∈ budgetSet sys p.1 i) ∧
         (∀ c : C, assignedCount p.2 c < sys.reserve c → p.1 c = none) },
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-! ### Cutoff equilibria and the three requirements -/

section Theorem

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]

omit [Fintype C] in
-- The number of individuals assigned to `c` is the size of their finite set.
private theorem assignedCount_eq_card (μ : I → Option C) (c : C) :
    assignedCount μ c = (univ.filter fun i => μ i = some c).card := by
  unfold assignedCount
  rw [Fintype.card_subtype]

omit [Fintype I] [Fintype C] [DecidableEq C] in
-- Every nonempty finite set of individuals has a lowest member in a priority order.
private theorem exists_lowest [Finite I] (P : PriorityOrder (Option I)) (s : Finset I)
    (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x = m ∨ P.above (some x) (some m) := by
  let r : I → I → Prop := fun x y => P.above (some y) (some x)
  have : IsTrans I r := ⟨fun _ _ _ hab hbc => P.trans hbc hab⟩
  have : Std.Irrefl r := ⟨fun _ => P.irrefl _⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨m, hm, hmin⟩ := hwf.has_min (s : Set I) (Finset.coe_nonempty.2 hs)
  refine ⟨m, hm, fun x hx => ?_⟩
  by_cases hxm : x = m
  · exact Or.inl hxm
  · rcases P.total (a := some x) (b := some m) (by simpa using hxm) with h | h
    · exact Or.inr h
    · exact absurd h (hmin x hx)

/-- **Cutoff equilibria are the eligible, non-wasteful, priority-respecting matchings.** In a
reserve system in which every category `c` has at least one reserved unit, `r c ≥ 1`, a matching
`μ` complies with eligibility requirements, is non-wasteful and respects priorities if and only if
there is a cutoff vector `f` such that `(f, μ)` is a cutoff equilibrium.

Source's version: Theorem 1 is stated there without the assumption `r c ≥ 1`, which its proof
uses when it takes the lowest-priority individual assigned to a full category.

Source: P. A. Pathak, T. Sönmez, M. U. Ünver and M. B. Yenmez, "Fair allocation of vaccines,
ventilators and antiviral treatments: Leaving no ethical value behind in health care rationing",
Management Science (2024), Section 3.4, Theorem 1, and its proof in Appendix C.1; read in the
authors' arXiv version (arXiv:2008.00374v3), as numbered there. -/
theorem exists_cutoffEquilibrium_iff (sys : ReserveSystem I C) (hr : ∀ c, 1 ≤ sys.reserve c)
    {μ : I → Option C} (hμ : IsMatching sys μ) :
    ((cutoffEquilibrium sys).1.compliesWithEligibility μ ∧
        (cutoffEquilibrium sys).1.isNonWasteful μ ∧
        (cutoffEquilibrium sys).1.respectsPriorities μ) ↔
      ∃ f, (cutoffEquilibrium sys).1.isCutoffEquilibrium (f, μ) := by
  classical
  obtain ⟨hE, hW, hP, hEq⟩ := (cutoffEquilibrium sys).2
  rw [hE, hW, hP]
  simp only [hEq]
  constructor
  · rintro ⟨helig, hwaste, hprio⟩
    -- the cutoff of a full category is its lowest-priority assignee, and `none` otherwise
    have hlow : ∀ c, assignedCount μ c = sys.reserve c → ∃ m, μ m = some c ∧
        ∀ x, μ x = some c → x = m ∨ (sys.priority c).above (some x) (some m) := by
      intro c hc
      have hne : (univ.filter fun i => μ i = some c).Nonempty := by
        rw [← card_pos, ← assignedCount_eq_card, hc]
        exact hr c
      obtain ⟨m, hm, h⟩ := exists_lowest (sys.priority c) _ hne
      exact ⟨m, (mem_filter.1 hm).2, fun x hx => h x (mem_filter.2 ⟨mem_univ x, hx⟩)⟩
    choose low hlowμ hlowmin using hlow
    let f : C → Option I := fun c =>
      if h : assignedCount μ c = sys.reserve c then some (low c h) else none
    have hfull : ∀ c (hc : assignedCount μ c = sys.reserve c), f c = some (low c hc) :=
      fun c hc => by simp only [f, hc, ↓reduceDIte]
    have hnotfull : ∀ c, assignedCount μ c ≠ sys.reserve c → f c = none := fun c hc => by
      simp only [f, hc, ↓reduceDIte]
    refine ⟨f, fun c => ?_, hμ, fun i c hic => ?_, fun i hi => ?_, fun c hc => ?_⟩
    · -- a cutoff vector
      by_cases hc : assignedCount μ c = sys.reserve c
      · rw [hfull c hc]
        exact Or.inr (helig _ c (hlowμ c hc))
      · exact Or.inl (hnotfull c hc)
    · -- assignments lie in the budget sets
      by_cases hc : assignedCount μ c = sys.reserve c
      · change some i = f c ∨ (sys.priority c).above (some i) (f c)
        rw [hfull c hc]
        rcases hlowmin c hc i hic with rfl | h
        · exact Or.inl rfl
        · exact Or.inr h
      · change some i = f c ∨ (sys.priority c).above (some i) (f c)
        rw [hnotfull c hc]
        exact Or.inr (helig i c hic)
    · -- an individual with a nonempty budget set is assigned within it
      obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.2 hi
      rcases hμi : μ i with _ | c'
      · exfalso
        change some i = f c ∨ (sys.priority c).above (some i) (f c) at hc
        by_cases hcf : assignedCount μ c = sys.reserve c
        · rw [hfull c hcf] at hc
          have hm := hprio (low c hcf) i c (hlowμ c hcf) hμi
          rcases hc with h | h
          · cases h
            rw [hlowμ c hcf] at hμi
            cases hμi
          · exact (sys.priority c).irrefl _ ((sys.priority c).trans h hm)
        · rw [hnotfull c hcf] at hc
          rcases hc with h | h
          · cases h
          · exact hcf (hwaste i c h hμi)
      · refine ⟨c', rfl, ?_⟩
        change some i = f c' ∨ (sys.priority c').above (some i) (f c')
        by_cases hc' : assignedCount μ c' = sys.reserve c'
        · rw [hfull c' hc']
          rcases hlowmin c' hc' i hμi with rfl | h
          · exact Or.inl rfl
          · exact Or.inr h
        · rw [hnotfull c' hc']
          exact Or.inr (helig i c' hμi)
    · -- market clearing
      exact hnotfull c (ne_of_lt hc)
  · rintro ⟨f, hf, -, hin, hbud, hclear⟩
    -- an unassigned individual has an empty budget set
    have hempty : ∀ i c, μ i = none → ¬ (some i = f c ∨ (sys.priority c).above (some i) (f c)) := by
      intro i c hi hc
      obtain ⟨c', hc', -⟩ := hbud i (Set.nonempty_iff_ne_empty.1 ⟨c, hc⟩)
      rw [hi] at hc'
      cases hc'
    refine ⟨fun i c hic => ?_, fun i c hel hi => ?_, fun i i' c hic hi' => ?_⟩
    · -- eligibility
      have hc : some i = f c ∨ (sys.priority c).above (some i) (f c) := hin i c hic
      rcases hf c with hfc | hfc
      · rcases hc with h | h
        · rw [hfc] at h
          cases h
        · rwa [hfc] at h
      · rcases hc with h | h
        · rwa [h]
        · exact (sys.priority c).trans h hfc
    · -- non-wastefulness
      have hfc : f c ≠ none := by
        intro hfc
        exact hempty i c hi (Or.inr (hfc ▸ hel))
      by_contra hne
      exact hfc (hclear c (lt_of_le_of_ne (hμ c) hne))
    · -- priorities
      have hc : some i = f c ∨ (sys.priority c).above (some i) (f c) := hin i c hic
      have hnot := hempty i' c hi'
      have hne : some i' ≠ f c := fun h => hnot (Or.inl h)
      rcases (sys.priority c).total hne with h | h
      · exact absurd (Or.inr h) hnot
      · rcases hc with h' | h'
        · rw [h']
          exact h
        · exact (sys.priority c).trans h' h

end Theorem

end MathlibExt.GameTheory.Matching.ReserveSystems
