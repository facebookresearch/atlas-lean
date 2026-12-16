/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Nfer.Basic
import Mathlib.Tactic.FinCases

/-!
Tests for data-free nfer: the clock predicates, the semantics of rules on the pools of
Kauffman, Larsen and Zimmermann's Example 1, well-formedness, evaluation orders, and
satisfiability on both specifications of their Example 2. Identifiers are numbered
`a = 0`, `b = 1`, `c = 2`, `d = 3` in Example 1 and `a = 0`, `b = 1`, `A = 2`, `B = 3`,
`η_T = 4`, `X = 5` in Example 2.
-/

namespace Cslib.Nfer.Tests

open Specification

/-- The interval `(η, s, e)`. -/
private def iv (η s e : ℕ) (h : s ≤ e := by decide) : Interval :=
  ⟨⟨(s, e), h⟩, η⟩

/-! ### Clock predicates -/

-- `before` and `meet` take the start of the first interval and the end of the second.
example : InclusivePredicate.before.Holds (iv 2 1 4) (iv 0 1 2) (iv 1 3 4) :=
  ⟨by decide, rfl, rfl⟩
example : ¬InclusivePredicate.before.Holds (iv 2 1 4) (iv 0 1 3) (iv 1 3 4) := fun h ↦ by
  simpa [iv] using h.1
example : InclusivePredicate.meet.Holds (iv 2 1 4) (iv 0 1 3) (iv 1 3 4) := ⟨rfl, rfl, rfl⟩

-- `overlap` produces the hull and `slice` the intersection of two overlapping intervals.
example : InclusivePredicate.overlap.Holds (iv 2 1 6) (iv 0 1 4) (iv 1 3 6) :=
  ⟨by decide, by decide, rfl, rfl⟩
example : InclusivePredicate.slice.Holds (iv 2 3 4) (iv 0 1 4) (iv 1 3 6) :=
  ⟨by decide, by decide, rfl, rfl⟩

-- Intervals that only touch do not overlap.
example (i : Interval) : ¬InclusivePredicate.overlap.Holds i (iv 0 1 3) (iv 1 3 6) := fun h ↦ by
  simpa [iv] using h.2.1

-- `during` requires the first interval to lie within the second, which gives the result.
example : InclusivePredicate.during.Holds (iv 2 1 6) (iv 0 2 3) (iv 1 1 6) :=
  ⟨rfl, by decide, by decide, rfl⟩

-- `contain` holds when the second interval lies within the first.
example : ExclusivePredicate.contain.Holds (iv 0 1 6) (iv 1 2 3) := ⟨by decide, by decide⟩
example : ¬ExclusivePredicate.contain.Holds (iv 0 2 3) (iv 1 1 6) := fun h ↦ by
  simpa [iv] using h.1

/-! ### Encodings -/

example : InclusivePredicate.equivFin .slice = 7 := rfl
example : ExclusivePredicate.equivFin.symm 1 = .follow := rfl
example : Rule.equivSum (.exclusive 1 3 .follow 2) = .inr (1, 3, .follow, 2) := rfl

/-! ### Example 1: iteration to a fixed point, exclusive rules and cycles -/

/-- The rule `c ← a meet b`. -/
private def δ₁ : Rule := .inclusive 2 0 .meet 1

/-- The rule `a ← c meet b`. -/
private def δ₂ : Rule := .inclusive 0 2 .meet 1

/-- The rule `b ← d unless follow c`. -/
private def δ₃ : Rule := .exclusive 1 3 .follow 2

/-- The pool `{(a, 0, 1), (b, 1, 2), (b, 2, 3), (b, 3, 4), (d, 4, 5)}`. -/
private def π₁ : Pool := {iv 0 0 1, iv 1 1 2, iv 1 2 3, iv 1 3 4, iv 3 4 5}

-- `R⟦δ₁⟧π₁ = {(c, 0, 2)}`.
private theorem apply_δ₁_π₁ : δ₁.apply π₁ = {iv 2 0 2} := by
  ext ⟨⟨⟨s, e⟩, h⟩, η⟩
  simp only [δ₁, Rule.apply, π₁, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i₁, hi₁, i₂, hi₂, rfl, e₁, e₂, h₁, h₂, h₃⟩
    rcases hi₁ with rfl | rfl | rfl | rfl | rfl <;> rcases hi₂ with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [iv]
  · intro hi
    simp only [iv, Interval.mk.injEq, NonemptyInterval.mk.injEq, Prod.mk.injEq] at hi
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hi
    exact ⟨iv 0 0 1, by simp, iv 1 1 2, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem applyRules_π₁ :
    applyRules [δ₁, δ₂] π₁ = π₁ ∪ δ₁.apply π₁ ∪ δ₂.apply (π₁ ∪ δ₁.apply π₁) := rfl

-- One application of `δ₁ δ₂` produces `(a, 0, 3)`, but not yet `(c, 0, 4)`.
private theorem mem_applyRules_π₁ : iv 0 0 3 ∈ applyRules [δ₁, δ₂] π₁ := by
  rw [applyRules_π₁, apply_δ₁_π₁]
  exact Or.inr ⟨iv 2 0 2, Or.inr rfl, iv 1 2 3, Or.inl (by simp [π₁]), rfl, rfl, rfl, rfl, rfl, rfl⟩

example : iv 2 0 4 ∉ applyRules [δ₁, δ₂] π₁ := by
  rw [applyRules_π₁, apply_δ₁_π₁]
  rintro ((h | h) | ⟨-, -, -, -, h, -⟩)
  · simp [π₁, iv] at h
  · simp [iv] at h
  · simp [iv] at h

-- Iterating `δ₁ δ₂` to a fixed point produces `(c, 0, 4)`.
private theorem mem_saturate_π₁ : iv 2 0 4 ∈ saturate [δ₁, δ₂] π₁ := by
  refine Set.mem_iUnion.mpr ⟨2, ?_⟩
  have hb : iv 1 3 4 ∈ applyRules [δ₁, δ₂] π₁ := subset_applyRules _ _ (by simp [π₁])
  show iv 2 0 4 ∈ applyRules [δ₁, δ₂] (applyRules [δ₁, δ₂] π₁)
  exact subset_applyRules [δ₂] _
    (Or.inr ⟨iv 0 0 3, mem_applyRules_π₁, iv 1 3 4, hb, rfl, rfl, rfl, rfl, rfl, rfl⟩)

-- Applied after one application of `δ₁ δ₂`, the exclusive rule `δ₃` produces `(b, 4, 5)`; once
-- `(c, 0, 4)` is present it no longer does.
example : iv 1 4 5 ∈ δ₃.apply (applyRules [δ₁, δ₂] π₁) := by
  refine ⟨iv 3 4 5, subset_applyRules _ _ (by simp [π₁]), rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨i₂, hi₂, -, e₂, hf⟩
  rw [applyRules_π₁, apply_δ₁_π₁] at hi₂
  rcases hi₂ with (h | h) | ⟨-, -, -, -, h, -⟩
  · simp only [π₁, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp_all [iv]
  · rw [Set.mem_singleton_iff] at h
    subst h
    simp [ExclusivePredicate.Holds, iv] at hf
  · simp [h] at e₂

example : iv 1 4 5 ∉ δ₃.apply (saturate [δ₁, δ₂] π₁) := by
  rintro ⟨i₁, -, -, e₁, hs, -, hno⟩
  refine hno ⟨iv 2 0 4, mem_saturate_π₁, fun h ↦ ?_, rfl, ?_⟩
  · simp [← h, iv] at e₁
  · simp only [ExclusivePredicate.Holds, ← hs]
    rfl

/-- The specification `δ₁ δ₂`. -/
private def D₁₂ : Specification := [δ₁, δ₂]

/-- The specification `δ₁ δ₂ δ₃`. -/
private def D₁₂₃ : Specification := [δ₁, δ₂, δ₃]

private instance instNeZeroD₁₂ : NeZero D₁₂.length := ⟨by decide⟩

private instance instNeZeroD₁₂₃ : NeZero D₁₂₃.length := ⟨by decide⟩

private theorem D₁₂_edge₀₁ : D₁₂.DependencyEdge 0 1 := by
  unfold DependencyEdge
  decide

private theorem D₁₂_edge₁₀ : D₁₂.DependencyEdge 1 0 := by
  unfold DependencyEdge
  decide

-- The cycle of inclusive rules `δ₁ δ₂` is allowed, and it forms one strongly connected component.
example : D₁₂.WellFormed := fun j hj ↦ by
  fin_cases j <;> exact (hj : False).elim

example : D₁₂.IsEvaluationOrder [[0, 1]] := by
  refine ⟨by decide, ?_, List.pairwise_singleton _ _⟩
  intro B hB
  rw [List.mem_singleton] at hB
  subst hB
  refine ⟨by simp, fun j _ k ↦ ⟨fun _ ↦ ?_, fun _ ↦ by fin_cases k <;> decide⟩⟩
  fin_cases j <;> fin_cases k
  · exact ⟨.refl, .refl⟩
  · exact ⟨.single D₁₂_edge₀₁, .single D₁₂_edge₁₀⟩
  · exact ⟨.single D₁₂_edge₁₀, .single D₁₂_edge₀₁⟩
  · exact ⟨.refl, .refl⟩

example : ¬D₁₂.IsEvaluationOrder [[0], [1]] := by
  rintro ⟨-, hB, -⟩
  have := ((hB [0] (by simp)).2 0 (by simp) 1).2 ⟨.single D₁₂_edge₀₁, .single D₁₂_edge₁₀⟩
  revert this
  decide

-- Adding the exclusive rule `δ₃` puts it on the cycle `δ₃ → δ₁ → δ₃`.
example : ¬D₁₂₃.WellFormed := by
  intro h
  have h20 : D₁₂₃.DependencyEdge 2 0 := by
    unfold DependencyEdge
    decide
  have h02 : D₁₂₃.DependencyEdge 0 2 := by
    unfold DependencyEdge
    decide
  exact h 2 trivial (.head h20 (.single h02))

/-! ### Example 2: satisfiability -/

/-- Positions are reachable only from earlier positions when every edge goes forward. -/
private theorem le_of_reflTransGen {D : Specification}
    (h : ∀ j k, D.DependencyEdge j k → j < k) {j k : Fin D.length}
    (hjk : Relation.ReflTransGen D.DependencyEdge j k) : j ≤ k := by
  induction hjk with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (h _ _ hbc).le

/-- When every edge goes forward, the positions one at a time in increasing order form an
evaluation order. -/
private theorem isEvaluationOrder_singletons {D : Specification}
    (h : ∀ j k, D.DependencyEdge j k → j < k) :
    D.IsEvaluationOrder ((List.finRange D.length).map fun j ↦ [j]) := by
  refine ⟨by rw [← List.flatMap_def, List.flatMap_singleton'], ?_, ?_⟩
  · intro B hB
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hB
    refine ⟨List.cons_ne_nil _ _, fun j' hj' k ↦ ?_⟩
    rw [List.mem_singleton] at hj'
    subst hj'
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨.refl, .refl⟩
    · rintro ⟨h₁, h₂⟩
      exact le_antisymm (le_of_reflTransGen h h₂) (le_of_reflTransGen h h₁)
  · refine List.pairwise_map.mpr ((List.pairwise_lt_finRange _).imp ?_)
    intro a b hab j hj k hk hjk
    rw [List.mem_singleton] at hj hk
    subst hj hk
    exact absurd (h _ _ hjk) (lt_asymm hab)

/-- The specification `A ← a before b`, `B ← A meet b`, `η_T ← A overlap B`. -/
private def Dsat : Specification :=
  [.inclusive 2 0 .before 1, .inclusive 3 2 .meet 1, .inclusive 4 2 .overlap 3]

/-- The specification `A ← b before X`, `B ← a meet b`, `η_T ← a overlap B`. -/
private def Dunsat : Specification :=
  [.inclusive 2 1 .before 5, .inclusive 3 0 .meet 1, .inclusive 4 0 .overlap 3]

private instance instNeZeroDsat : NeZero Dsat.length := ⟨by decide⟩

private instance instNeZeroDunsat : NeZero Dunsat.length := ⟨by decide⟩

private theorem Dsat_wellFormed : Dsat.WellFormed := fun j hj ↦ by
  fin_cases j <;> exact (hj : False).elim

private theorem Dunsat_wellFormed : Dunsat.WellFormed := fun j hj ↦ by
  fin_cases j <;> exact (hj : False).elim

private theorem Dsat_order : Dsat.IsEvaluationOrder [[0], [1], [2]] :=
  isEvaluationOrder_singletons (by unfold DependencyEdge; decide)

private theorem Dunsat_order : Dunsat.IsEvaluationOrder [[0], [1], [2]] :=
  isEvaluationOrder_singletons (by unfold DependencyEdge; decide)

private theorem mem_saturate_singleton {δ : Rule} {π : Pool} {i : Interval}
    (h : i ∈ δ.apply π) : i ∈ saturate [δ] π :=
  Set.mem_iUnion.mpr ⟨1, Or.inr h⟩

-- The trace `(a, 1) (b, 2)` satisfies `Dsat`: its evaluation contains `(η_T, 1, 2)`.
example : Dsat.Satisfiable [0, 1] 4 := by
  rw [satisfiable_iff_of_isEvaluationOrder Dsat_wellFormed Dsat_order]
  refine ⟨[⟨0, 1⟩, ⟨1, 2⟩], by simp, by simp [IsTrace], by simp, iv 4 1 2, ?_, rfl⟩
  set π := initialPool [⟨0, 1⟩, ⟨1, 2⟩]
  have ha : iv 0 1 1 ∈ π := ⟨⟨0, 1⟩, by simp, rfl, rfl, rfl⟩
  have hb : iv 1 2 2 ∈ π := ⟨⟨1, 2⟩, by simp, rfl, rfl, rfl⟩
  have hA : iv 2 1 2 ∈ saturate [Dsat.get 0] π :=
    mem_saturate_singleton ⟨iv 0 1 1, ha, iv 1 2 2, hb, rfl, rfl, rfl, by decide, rfl, rfl⟩
  have hB : iv 3 1 2 ∈ saturate [Dsat.get 1] (saturate [Dsat.get 0] π) :=
    mem_saturate_singleton ⟨iv 2 1 2, hA, iv 1 2 2, subset_saturate _ _ hb, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  exact mem_saturate_singleton ⟨iv 2 1 2, subset_saturate _ _ hA, iv 3 1 2, hB, rfl, rfl, rfl,
    by decide, by decide, rfl, rfl⟩

-- No trace with identifiers `a` and `b` satisfies `Dunsat`: every interval it produces is
-- atomic and labeled `a`, `b` or `B`.
example : ¬Dunsat.Satisfiable [0, 1] 4 := by
  rw [satisfiable_iff_of_isEvaluationOrder Dunsat_wellFormed Dunsat_order]
  rintro ⟨τ, -, -, hin, i, hi, hid⟩
  let X : Pool := {i | i.fst = i.snd ∧ (i.id = 0 ∨ i.id = 1 ∨ i.id = 3)}
  have hX : ∀ δ ∈ Dunsat, δ.apply X ⊆ X := by
    intro δ hδ
    simp only [Dunsat, List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl | rfl <;>
      rintro i ⟨i₁, ⟨a₁, b₁⟩, i₂, ⟨a₂, b₂⟩, h₀, e₁, e₂, hh⟩ <;>
      simp only [InclusivePredicate.Holds] at hh <;>
      first | omega | exact ⟨by omega, by omega⟩
  have hincl : ∀ δ ∈ Dunsat, ¬δ.IsExclusive := by
    intro δ hδ
    simp only [Dunsat, List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl | rfl <;> exact id
  have hmem : ∀ (j : Fin Dunsat.length), ∀ δ ∈ [Dunsat.get j], δ ∈ Dunsat := fun j δ hδ ↦ by
    rw [List.mem_singleton] at hδ
    exact hδ ▸ List.get_mem _ _
  have h₀ : initialPool τ ⊆ X := by
    rintro i ⟨e, he, h₁, h₂, h₃⟩
    have := hin e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    exact ⟨h₂.trans h₃.symm, by omega⟩
  have hsub : ∀ (j : Fin Dunsat.length) (π : Pool), π ⊆ X → saturate [Dunsat.get j] π ⊆ X :=
    fun j _ hπ ↦ saturate_subset_of_closed (fun δ hδ ↦ hincl δ (hmem j δ hδ))
      (fun δ hδ ↦ hX δ (hmem j δ hδ)) hπ
  have := (hsub 2 _ (hsub 1 _ (hsub 0 _ h₀)) hi).2
  omega

/-! ### Independence of the evaluation order -/

/-- The specification `A ← a before b`, `B ← a meet b`, whose two rules do not depend on each
other. -/
private def Dpar : Specification := [.inclusive 2 0 .before 1, .inclusive 3 0 .meet 1]

private instance instNeZeroDpar : NeZero Dpar.length := ⟨by decide⟩

private theorem Dpar_edge (j k : Fin Dpar.length) : ¬Dpar.DependencyEdge j k := by
  revert j k
  unfold DependencyEdge
  decide

private theorem Dpar_eq_of_reflTransGen {j k : Fin Dpar.length}
    (h : Relation.ReflTransGen Dpar.DependencyEdge j k) : k = j := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
  · exact h
  · cases h with
    | single h => exact absurd h (Dpar_edge _ _)
    | tail _ h => exact absurd h (Dpar_edge _ _)

/-- Every arrangement of the positions of `Dpar` one at a time is an evaluation order. -/
private theorem Dpar_isEvaluationOrder {L : List (List (Fin Dpar.length))}
    (hL : L.flatten.Perm (List.finRange Dpar.length)) (hB : ∀ B ∈ L, ∃ j, B = [j]) :
    Dpar.IsEvaluationOrder L := by
  refine ⟨hL, fun B hB' ↦ ?_, List.pairwise_of_forall fun _ _ _ _ _ _ ↦ Dpar_edge _ _⟩
  obtain ⟨j, rfl⟩ := hB B hB'
  refine ⟨List.cons_ne_nil _ _, fun j' hj' k ↦ ?_⟩
  rw [List.mem_singleton] at hj' ⊢
  subst hj'
  exact ⟨fun h ↦ h ▸ ⟨.refl, .refl⟩, fun ⟨h₁, _⟩ ↦ Dpar_eq_of_reflTransGen h₁⟩

-- The two rules of `Dpar` can be evaluated in either order, with the same result.
example (π : Pool) : Dpar.evaluate [[0], [1]] π = Dpar.evaluate [[1], [0]] π :=
  evaluate_eq_of_wellFormed (fun j hj ↦ by fin_cases j <;> exact (hj : False).elim)
    (Dpar_isEvaluationOrder (by decide) (by simp))
    (Dpar_isEvaluationOrder (by decide) (by simp)) π

end Cslib.Nfer.Tests
