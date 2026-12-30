/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.FollowTheLeaderIID

/-! # Tests for `CSLibExt.MachineLearning.FollowTheLeaderIID` -/

namespace CSLibExtTest.MachineLearning.FollowTheLeaderIID

open MeasureTheory ProbabilityTheory Finset Real CSLibExt.MachineLearning.FollowTheLeaderIID

-- Test section: with two experts the bound is the single term `Δ + 2 / Δ`, whatever the horizon.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ℓ : ℕ → Ω → Bool → ℝ) (hℓ : ∀ t, Measurable (ℓ t)) (hind : iIndepFun ℓ P)
    (h01 : ∀ t ω i, ℓ t ω i ∈ Set.Icc (0 : ℝ) 1) (m : Bool → ℝ)
    (hm : ∀ t i, ∫ ω, ℓ t ω i ∂P = m i) (hgap : m false < m true) (I : ℕ → Ω → Bool)
    (hI : ∀ t i, MeasurableSet {ω | I t ω = i})
    (hlead : ∀ t ω j, ∑ s ∈ range t, ℓ s ω (I t ω) ≤ ∑ s ∈ range t, ℓ s ω j) (T : ℕ) :
    ∑ t ∈ range T, ∫ ω, (m (I t ω) - m false) ∂P ≤
      (m true - m false) + 2 / (m true - m false) := by
  have h := integral_pseudoRegret_le ℓ hℓ hind h01 m hm false
    (fun i => by cases i <;> simp [hgap.le]) I hI hlead T
  have hfilter : (univ : Finset Bool).filter (fun i => m false < m i) = {true} := by
    ext i
    cases i <;> simp [hgap]
  rw [hfilter, sum_singleton] at h
  exact h

-- Test section: the hypotheses can be met. On a one-point space every family of random variables is
-- independent; expert `false` always loses `0` and expert `true` always loses `1`, and the play
-- that always picks `false` follows the leader. The bound reads `0 ≤ 1 + 2 / 1`.
theorem iIndepFun_unit {β : ℕ → Type*} [∀ t, MeasurableSpace (β t)] (f : ∀ t, Unit → β t) :
    iIndepFun f (Measure.dirac ()) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s _
  simp only [Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator, Pi.one_apply]
  rw [prod_boole]
  simp only [Set.mem_iInter₂, Set.mem_preimage]

example (T : ℕ) :
    ∑ t ∈ range T, ∫ ω, ((fun i : Bool => if i then (1 : ℝ) else 0) ((fun _ _ => false) t ω) -
        (fun i : Bool => if i then (1 : ℝ) else 0) false) ∂(Measure.dirac ()) ≤
      ∑ i ∈ (univ : Finset Bool).filter (fun i => (fun i : Bool => if i then (1 : ℝ) else 0) false <
          (fun i : Bool => if i then (1 : ℝ) else 0) i),
        (((fun i : Bool => if i then (1 : ℝ) else 0) i -
            (fun i : Bool => if i then (1 : ℝ) else 0) false) +
          2 / ((fun i : Bool => if i then (1 : ℝ) else 0) i -
            (fun i : Bool => if i then (1 : ℝ) else 0) false)) :=
  integral_pseudoRegret_le (P := Measure.dirac ()) (fun _ _ i => if i then (1 : ℝ) else 0)
    (fun _ => measurable_const) (iIndepFun_unit _)
    (fun _ _ i => by cases i <;> simp) (fun i : Bool => if i then (1 : ℝ) else 0)
    (fun _ i => by simp)
    false (fun i => by cases i <;> simp) (fun _ _ => false)
    (fun _ _ => MeasurableSet.of_discrete)
    (fun t _ j => sum_le_sum fun _ _ => by cases j <;> simp) T

end CSLibExtTest.MachineLearning.FollowTheLeaderIID
