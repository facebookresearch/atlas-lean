/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.DecisiveReachabilityApproximation
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Tests for decisive reachability approximation

One effective family covers immediate success, success after one step, and an unreachable
empty target. The successor list repeats the sole successor.
-/

namespace CSLibExtTest.TheoryOfComputation.DecisiveReachabilityApproximation

open Cslib.Probabilistic Cslib.ProbabilisticCounterMachinesWanted MeasureTheory
open scoped ENNReal

/-- Both starts transition deterministically to `true`. -/
private noncomputable def chains : Bool → DTMC Bool Empty := fun _ ↦
  { initial := false, transition := fun _ ↦ PMF.pure true, label := fun _ ↦ ∅ }

/-- The index selects either the empty set or the singleton absorbing state. -/
private def targets (i : Bool) : Set Bool := {s | i = true ∧ s = true}

/-- From either start, reachability is equivalent to the index being `true`. -/
private theorem reaches_iff (i s : Bool) : Reaches (chains i) s (targets i) ↔ i = true := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h.1
  · rintro rfl
    let p : (chains true).FinitePath s 1 :=
      { states := fun j ↦ if j = 0 then s else true
        starts := by simp
        step_pos := by
          intro j
          simp [chains, PMF.pure_apply] }
    exact ⟨1, p, rfl, rfl⟩

/-- Exact family data with repeated entries in the successor list. -/
private def effective : EffectiveReachabilityFamilyData chains targets where
  target p := p.1 && p.2
  target_computable := (Primrec.dom_bool₂ (· && ·)).to_comp
  mem_target_iff i s := by simp [targets]
  successors _ := [true, true]
  successors_computable := Computable.const _
  mem_successors_iff i s t := by cases t <;> simp [chains, PMF.pure_apply]
  probability p := cond p.2 (1, 0) (0, 0)
  probability_computable := Computable.snd.cond (Computable.const _) (Computable.const _)
  probability_eq i s t := by
    cases t <;> simp [chains, PMF.pure_apply, NonnegativeRationalCode.value]
  canReach := Prod.fst
  canReach_computable := Computable.fst
  canReach_iff i s := (reaches_iff i s).symm

/-- Every path visits `true` at time one. -/
private theorem next_true (i s : Bool) (ω : (chains i).InfinitePath s) : ω.states 1 = true := by
  by_contra ht
  have h := ω.step_pos 0
  simp [chains, PMF.pure_apply, ht] at h

/-- Every input is decided by the first step. -/
private theorem decisive (i s : Bool) : Decisive (chains i) s (targets i) := by
  rw [decisive_iff_ae_eventually]
  apply Filter.Eventually.of_forall
  intro ω
  cases i
  · exact ⟨0, Or.inr (by simp [reaches_iff])⟩
  · exact ⟨1, Or.inl ⟨rfl, next_true _ _ ω⟩⟩

example : Partrec₂ (decisiveReachabilityApproximation chains targets effective).1 :=
  (decisiveReachabilityApproximation chains targets effective).2.1

-- Works for either start state, including when the initial state is already in the target.
example (s : Bool) (ε : NonnegativeRationalCode) (hε : 0 < ε.value) :
    ∃ a, (decisiveReachabilityApproximation chains targets effective).1 (true, s) ε = Part.some a ∧
      ENNReal.ofReal (a.1.value : ℝ) ≤ 1 ∧ 1 ≤ ENNReal.ofReal (a.2.value : ℝ) ∧
        a.2.value - a.1.value ≤ ε.value := by
  have he : reachabilityEvent (chains true) s (targets true) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ ⟨1, rfl, next_true _ _ ω⟩
  obtain ⟨a, ha, _, hl, hu, hw⟩ :=
    (decisiveReachabilityApproximation chains targets effective).2.2 true s ε (decisive _ _) hε
  rw [reachabilityProbability, he, measure_univ] at hl hu
  exact ⟨a, ha, hl, hu, hw⟩

-- With the empty target the lower bound must be zero, even at a non-reduced precision.
example (s : Bool) :
    ∃ a, (decisiveReachabilityApproximation chains targets effective).1 (false, s) (2, 5) =
      Part.some a ∧ ENNReal.ofReal (a.1.value : ℝ) = 0 ∧ a.2.value - a.1.value ≤ 1 / 3 := by
  have he : reachabilityEvent (chains false) s (targets false) = ∅ := by
    ext ω
    simp [reachabilityEvent, targets]
  have hp : NonnegativeRationalCode.value (2, 5) = 1 / 3 := by
    norm_num [NonnegativeRationalCode.value]
  obtain ⟨a, ha, _, hl, _, hw⟩ :=
    (decisiveReachabilityApproximation chains targets effective).2.2 false s (2, 5)
      (decisive _ _) (by rw [hp]; norm_num)
  rw [reachabilityProbability, he, measure_empty] at hl
  rw [hp] at hw
  exact ⟨a, ha, nonpos_iff_eq_zero.mp hl, hw⟩

end CSLibExtTest.TheoryOfComputation.DecisiveReachabilityApproximation
