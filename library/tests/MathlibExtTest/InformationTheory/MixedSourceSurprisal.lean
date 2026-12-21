/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MixedSourceSurprisal

open InformationTheory Real MeasureTheory ProbabilityTheory Filter
open scoped Topology

-- Two identical, deterministic components have zero asymptotic surprisal even with unequal priors.
example := by
  let μ : Measure Unit := Measure.dirac ()
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  have h := mixed_source_surprisal μ (fun (_ : Bool) (_ : Unit) => (1:ℝ))
    (fun k : Bool => if k then (1:ℝ)/3 else 2/3) (by norm_num) (by simp)
    (by intro k; cases k <;> norm_num) (by norm_num) true (fun _ _ => ())
    (fun _ => measurable_const) (fun _ _ _ => indepFun_const_left _ _)
    (fun _ => IdentDistrib.refl measurable_const.aemeasurable)
    (by intro x; cases x; simp [μ])
  simpa only [log_one,mul_zero,Finset.sum_const_zero,neg_zero] using h
