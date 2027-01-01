/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GraphicalModels.RolledGraph

/-!
# Tests for rolling time-series graphs

Delayed feedback, zero-delay exclusions, time-specific control and recovery of inputs.
-/

namespace Cslib.MachineLearning.GraphicalModels.TimeSeries.Tests

open Relation

private def feedback (x y : Node Bool 1) : Prop := x.2 < y.2

example : rolled feedback 1 true true :=
  ⟨0, 1, by unfold feedback; decide, by decide, by decide, fun _ => by decide⟩

example : rolled feedback 7 true true :=
  rolled_mono feedback (show 1 ≤ 7 by decide) true true
    ⟨0, 1, by unfold feedback; decide, by decide, by decide, fun _ => by decide⟩

example (G : Node Bool 1 → Node Bool 1 → Prop) : ¬rolled G 0 true true := by
  rintro ⟨s, t, _, _, h, hs⟩
  exact (Nat.not_lt_of_ge h) (hs rfl)

example (x : Node Bool 1) : ¬TransGen feedback x x := by
  apply acyclic_of_slices (fun _ _ e => le_of_lt e) _ x
  intro t v h
  cases h with
  | single e | tail _ e => exact (lt_irrefl t) e

private def drive (x y : Node Bool 1) : Prop := x.1 = false ∧ y.1 = true ∧ x.2 = y.2

example : ¬rolled (ablate drive {false}) 0 false true := by
  rw [rolled_ablate]
  simp

example : ¬rolled (ablate drive {true}) 0 false true := by
  rw [rolled_ablate]
  simp

example : ¬control drive {true} {0} (false, 0) (true, 0) :=
  fun h => h.2 ⟨rfl, rfl⟩

example : rolled (control drive {true} {0}) 0 false true := by
  rw [rolled_control]
  exact ⟨1, 1, ⟨rfl, rfl, rfl⟩, ⟨le_rfl, le_rfl, by simp⟩, Or.inr (by decide)⟩

-- Time zero has no inputs. At time one a variable receives its own previous value.
private def previous (y : Node Bool 1) (_i : Fin y.2.val) : Node Bool 1 := (y.1, 0)

example (u v : Bool) :
    rolled (inputGraph (p := fun y => y.2.val) previous) 1 u v ↔ u = v := by
  rw [rolled_inputGraph]
  · exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨1, ⟨0, Nat.zero_lt_one⟩, h.symm⟩⟩
  · intro y i
    exact ⟨Fin.zero_le _, Nat.le_of_lt_succ y.2.isLt, fun _ => Nat.zero_lt_of_lt i.isLt⟩

-- Positive arity at every node is possible on an infinite descending chain of parents.
private def successorInput (y : Node ℕ 0) (_ : Fin 1) : Node ℕ 0 := (y.1 + 1, y.2)

open MeasureTheory ProbabilityTheory

example : IsStructuralSeries (p := fun _ => 1) successorInput (Measure.dirac ())
    (fun _ _ => ()) 0 (fun _ _ => ()) (fun _ _ => ()) := by
  refine ⟨inferInstance, fun _ => measurable_const, fun _ => measurable_const, ?_,
    fun _ => measurable_const, fun _ => le_rfl, ?_, ?_, fun _ _ => rfl⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    by_cases h : ∀ i ∈ s, () ∈ sets i
    · rw [Finset.prod_eq_one (fun i hi => by simp [h i hi]), Measure.dirac_apply,
        Set.indicator_of_mem]
      · rfl
      · exact Set.mem_iInter₂.mpr h
    · push Not at h
      obtain ⟨i, hi, hn⟩ := h
      rw [Finset.prod_eq_zero hi (by simp [hn]), Measure.dirac_apply,
        Set.indicator_of_notMem]
      exact fun hall => hn (Set.mem_iInter₂.mp hall i hi)
  · intro y i
    exact ⟨le_rfl, le_rfl, fun he => (Nat.succ_ne_self y.1 he).elim⟩
  · intro t v h
    have lower {w : ℕ} (path : TransGen (fun a b =>
        inputGraph (p := fun _ => 1) successorInput (a, t) (b, t)) v w) : w < v := by
      induction path with
      | single e =>
        obtain ⟨_, he⟩ := e
        exact Nat.lt_of_succ_le (congrArg Prod.fst he).le
      | tail _ e ih =>
        obtain ⟨_, he⟩ := e
        exact lt_trans (Nat.lt_of_succ_le (congrArg Prod.fst he).le) ih
    exact lt_irrefl v (lower h)

end Cslib.MachineLearning.GraphicalModels.TimeSeries.Tests
