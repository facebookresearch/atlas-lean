/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.ExponentialOrderSpacings

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Statistics.Measurement (orderStatistic)

-- For two iid rate-one exponential thresholds the actual first jump and the spacing after it
-- both exceed log 2 with probability (1/4)(1/2), not (1/2)² as for unsorted threshold coordinates.
example : (Measure.pi (fun _ : Fin 2 => expMeasure 1)).real
    {z | ∀ i, log 2 < consecutiveGap (orderStatistic z) i} = 1/8 := by
  let A : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ => Ioi (log 2))
  have hm : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have h := (exponential_order_spacings 2).measureReal_eq (p := fun z => z ∈ A) hm
  have he : {z : Fin 2 → ℝ | ∀ i, log 2 < consecutiveGap (orderStatistic z) i} =
      {z | consecutiveGap (orderStatistic z) ∈ A} := by ext; simp [A]
  rw [he, h]
  change (Measure.pi (fun i : Fin 2 => expMeasure ((2 - i.val : ℕ) : ℝ))).real A = _
  have (i : Fin 2) : IsProbabilityMeasure (expMeasure ((2 - i.val : ℕ) : ℝ)) :=
    isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt))
  have htail (r : ℝ) (hr : 0 < r) : (expMeasure r).real (Ioi (log 2)) = exp (-(r * log 2)) := by
    let := isProbabilityMeasure_expMeasure hr
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      cdf_expMeasure_eq hr, ite_eq_left (log_nonneg (by norm_num)), sub_sub_cancel]
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
  rw [show ((0 : Fin 2) : ℕ) = 0 from rfl, show ((1 : Fin 2) : ℕ) = 1 from rfl]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one]
  change (expMeasure 2).real (Ioi (log 2)) * (expMeasure 1).real (Ioi (log 2)) = _
  rw [htail _ (by norm_num), htail _ zero_lt_one, two_mul, one_mul, neg_add, exp_add,
    exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num
