/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.FiveStateIBD

/-! # Tests for the five-state IBD hidden Markov model -/

namespace WantedExt.Biology.StatisticalGenetics.FiveStateIBDWanted

open WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted
open MathlibExt.Probability.InhomogeneousPathSums

-- The statement, with its exact type.
example
    (n : ℕ) (pos : Fin (n + 1) → ℝ) (hpos : Monotone pos)
    (ibdIn ibdOut ibdSwitch : ℝ) (hin : 0 ≤ ibdIn) (hout : 0 ≤ ibdOut)
    (hswitch : 0 ≤ ibdSwitch)
    (μ : State → ℝ) (hμ0 : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1)
    (E : Fin (n + 1) → State → ℝ) (hE : ∀ l s, 0 ≤ E l s)
    (c : CallingParameters) :
    let Q := generator ibdIn ibdOut ibdSwitch
    let A := fun l : Fin n =>
      transition ibdIn ibdOut ibdSwitch (pos l.succ - pos l.castSucc)
    (∀ j : Bool × Bool, Q none (some j) = ibdIn ∧ Q (some j) none = ibdOut) ∧
    (∀ j k : Bool × Bool, j ≠ k → Q (some j) (some k) = ibdSwitch) ∧
    (∀ s, Q s s = -∑ t : State, if t = s then 0 else Q s t) ∧
    (∀ s, ∑ t, Q s t = 0) ∧
    (∀ l : Fin n, 0 ≤ pos l.succ - pos l.castSucc ∧
      A l = NormedSpace.exp ((pos l.succ - pos l.castSucc) • Q) ∧
      (∀ s t, 0 ≤ A l s t) ∧ (∀ s, ∑ t, A l s t = 1)) ∧
    (0 < evidence n μ A E →
      (∀ l : Fin (n + 1),
        evidence n μ A E = ∑ s,
          forwardVec (initialWeights n μ E) (stepWeights n A E) l.val s *
            backwardVec (stepWeights n A E) (fun _ => (1 : ℝ)) (n - l.val) l.val s) ∧
      (∀ l s, posterior n μ A E l s =
        (∑ z : Fin (n + 1) → State, if z l = s then
          pathWeight (initialWeights n μ E) (stepWeights n A E) n z else 0) /
            evidence n μ A E) ∧
      (∀ l s, posterior n μ A E l s ∈ Set.Icc 0 1) ∧
      (∀ l, ∑ s, posterior n μ A E l s = 1) ∧
      let p0 := fun l => posterior n μ A E l none
      let runs := longRuns n pos p0 c
      (∀ a, a ∈ runs ↔ maximalRun n p0 c.posteriorThreshold a ∧
        c.minimumLength < geneticLength n pos a) ∧
      (∀ a, a ∈ calledSegments n pos p0 c ↔
        (∃ u ∈ runs, ∃ v ∈ runs,
          a = (u.1, v.2) ∧ Relation.ReflTransGen (mergeNext n pos c runs) u v ∧
            (∀ d ∈ runs, ¬ mergeNext n pos c runs d u) ∧
            (∀ d ∈ runs, ¬ mergeNext n pos c runs v d)) ∧
        c.minimumDensity ≤ markerDensity n pos a)) :=
  fiveStateIBD_forwardBackward_calling n pos hpos ibdIn ibdOut ibdSwitch hin hout hswitch μ hμ0
    hμ1 E hE c

/-- The entry rate `1` from the non-IBD state into the pair `some (true, false)`. -/
example : generator 1 2 3 none (some (true, false)) = 1 := by
  have h := fiveStateIBD_forwardBackward_calling_of_nonneg 0 (fun _ => 0) monotone_const 1 2 3
    zero_le_one zero_le_two zero_le_three (fun _ => 0) (fun _ => le_rfl) (fun _ _ => 1)
    (fun _ _ => zero_le_one) ⟨0, 0, 0, 0, 0⟩
  dsimp only at h
  exact (h.1 (true, false)).1

/-- The general form allows initial weights that do not sum to `1`: with weight `2` on the non-IBD
state and a single marker, the posteriors still sum to `1`. -/
example (c : CallingParameters) :
    ∑ s, posterior 0 (fun s => if s = none then 2 else 0) (fun _ => transition 1 1 1 (0 - 0))
      (fun _ _ => 1) 0 s = 1 := by
  have h := fiveStateIBD_forwardBackward_calling_of_nonneg 0 (fun _ => 0) monotone_const 1 1 1
    zero_le_one zero_le_one zero_le_one (fun s => if s = none then 2 else 0)
    (fun s => by split_ifs <;> norm_num) (fun _ _ => 1) (fun _ _ => zero_le_one) c
  dsimp only at h
  refine (h.2.2.2.2.2 ?_).2.2.2.1 0
  have h1 := sum_pathWeight_mul_eq_sum_mul_backwardVec
    (initialWeights 0 (fun s : State => if s = none then (2 : ℝ) else 0) (fun _ _ => 1))
    (stepWeights 0 (fun _ => transition 1 1 1 (0 - 0)) (fun _ _ => 1)) (fun _ => (1 : ℝ)) 0
  simp only [mul_one, backwardVec] at h1
  unfold evidence
  rw [h1]
  simp [initialWeights]

/-- With non-IBD posteriors `1/10, 1/10, 9/10` at three markers and the threshold `1/2`, the first
two markers form a maximal run. -/
example : maximalRun 2 ![1 / 10, 1 / 10, 9 / 10] (1 / 2) (0, 1) := by
  refine ⟨by decide, fun l h1 h2 => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · fin_cases l <;> simp_all <;> norm_num
  · simp at hl
  · obtain rfl : l = 2 := Fin.ext (by simp at hl ⊢; omega)
    norm_num

end WantedExt.Biology.StatisticalGenetics.FiveStateIBDWanted
