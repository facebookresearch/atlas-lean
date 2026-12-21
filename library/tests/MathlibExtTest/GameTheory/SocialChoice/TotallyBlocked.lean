/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import MathlibExt.GameTheory.SocialChoice.TotallyBlocked

/-! # Tests for totally blocked sets of feasible binary evaluations -/

namespace MathlibExt.GameTheory.SocialChoice.BinaryAggregation

/-! ### The doctrinal paradox: Example 1 of Dokow and Holzman -/

-- The third issue is the conjunction of the first two.
private def conj : Set (Fin 3 → Fin 2) := {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 1]}

private instance : DecidablePred (· ∈ conj) := fun y =>
  inferInstanceAs (Decidable (y = ![0, 0, 0] ∨ y = ![0, 1, 0] ∨ y = ![1, 0, 0] ∨ y = ![1, 1, 1]))

example : IsNonDegenerate conj := by decide

-- Its three minimally infeasible partial evaluations, `(0, ·, 1)`, `(·, 0, 1)` and `(1, 1, 0)`.
example : IsMIPE conj {0, 2} fun j => if j.1 = 0 then 0 else 1 := by decide

example : IsMIPE conj {1, 2} fun j => if j.1 = 1 then 0 else 1 := by decide

example : IsMIPE conj Finset.univ fun j => if j.1 = 2 then 0 else 1 := by decide

-- They have at least two issues each, as every minimally infeasible partial evaluation of a
-- non-degenerate set does.
example {K : Finset (Fin 3)} {x : K → Fin 2} (h : IsMIPE conj K x) : 2 ≤ K.card :=
  h.two_le_card (by decide)

-- They are its only ones.
example :
    ∑ K : Finset (Fin 3), (Finset.univ.filter fun x : K → Fin 2 => IsMIPE conj K x).card = 3 := by
  decide

-- `G_X` has exactly the ten arcs that the source lists: `0_1 → 0_3`, `1_3 → 1_1`, `0_2 → 0_3`,
-- `1_3 → 1_2`, `1_1 → 0_2`, `1_1 → 1_3`, `1_2 → 0_1`, `1_2 → 1_3`, `0_3 → 0_1` and `0_3 → 0_2`.
example :
    (Finset.univ.filter fun p : (Fin 2 × Fin 3) × (Fin 2 × Fin 3) =>
        (mipeGraph conj).Adj p.1 p.2) =
      {((0, 0), (0, 2)), ((1, 2), (1, 0)), ((0, 1), (0, 2)), ((1, 2), (1, 1)), ((1, 0), (0, 1)),
        ((1, 0), (1, 2)), ((1, 1), (0, 0)), ((1, 1), (1, 2)), ((0, 2), (0, 0)),
        ((0, 2), (0, 1))} := by
  decide

-- No arc goes from a `0`-vertex to a `1`-vertex, so `X` is not totally blocked.
private theorem conj_adj_zero :
    ∀ a b, (mipeGraph conj).Adj a b → a.1 = 0 → b.1 = 0 := by
  decide

example : ¬IsTotallyBlocked conj := by
  rintro ⟨-, h⟩
  have key : ∀ b, Relation.ReflTransGen (mipeGraph conj).Adj (0, 0) b → b.1 = 0 := by
    intro b hb
    induction hb with
    | refl => rfl
    | tail _ hab ih => exact conj_adj_zero _ _ hab ih
  exact absurd (key (1, 0) (h _ _)) (by decide)

-- The law of contrapositives, on the arc `0_1 → 0_3`.
example : (mipeGraph conj).Adj (1 - 0, 2) (1 - 0, 0) :=
  (mipeGraph_adj_iff 0 0 0 2).mp (by decide)

/-! ### Exactly one issue takes position `1` -/

private def single : Set (Fin 3 → Fin 2) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}

private instance : DecidablePred (· ∈ single) := fun y =>
  inferInstanceAs (Decidable (y = ![1, 0, 0] ∨ y = ![0, 1, 0] ∨ y = ![0, 0, 1]))

-- A cycle through the six vertices `0_1, 1_2, 0_3, 1_1, 0_2, 1_3`.
private def cycle : Fin 6 → Fin 2 × Fin 3 := ![(0, 0), (1, 1), (0, 2), (1, 0), (0, 1), (1, 2)]

private theorem cycle_adj : ∀ i, (mipeGraph single).Adj (cycle i) (cycle (i + 1)) := by
  decide

private theorem reach_cycle (k : ℕ) (i : Fin 6) :
    Relation.ReflTransGen (mipeGraph single).Adj (cycle i) (cycle ((· + 1)^[k] i)) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (cycle_adj _)

example : IsTotallyBlocked single := by
  refine ⟨by decide, fun a b => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, cycle i = a := by revert a; decide
  obtain ⟨j, rfl⟩ : ∃ j, cycle j = b := by revert b; decide
  obtain ⟨k, -, hk⟩ : ∃ k < 6, (· + 1)^[k] i = j := by revert i j; decide
  exact hk ▸ reach_cycle k i

/-! ### Edge cases -/

-- With `X` empty, the evaluation of no issue is minimally infeasible, and `G_X` has no arcs.
example (x : (∅ : Finset (Fin 2)) → Fin 2) : IsMIPE (∅ : Set (Fin 2 → Fin 2)) ∅ x :=
  ⟨fun h => by simpa using (isFeasibleEval_empty_iff _ x).mp h,
    fun _ h => absurd h (Finset.not_ssubset_empty _)⟩

example : ∀ a b, ¬(mipeGraph (∅ : Set (Fin 2 → Fin 2))).Adj a b := by
  decide

-- With no issues, every set of evaluations is totally blocked.
example (X : Set (Fin 0 → Fin 2)) : IsTotallyBlocked X :=
  ⟨fun j => j.elim0, fun a => a.2.elim0⟩

end MathlibExt.GameTheory.SocialChoice.BinaryAggregation
