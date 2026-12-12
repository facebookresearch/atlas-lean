/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianIntervalMomentIdentification
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory Polynomial

example (μ : Measure ℝ) [NullSingletonClass μ] (a b : ℝ) (f : ℝ → ℝ)
    (r : ℝ → ℝ) (hr : ∀ x,r x=if (x-a)*(x-b)<0 then 1 else 0)
    (hf : ∀ᵐ x ∂μ,f x∈Set.Icc (0:ℝ) 1)
    (ir : ∀ j≤2,Integrable (fun x => x^j*r x) μ)
    (ifn : ∀ j≤2,Integrable (fun x => x^j*f x) μ)
    (same : ∀ j<2,(∫ x,x^j*f x ∂μ)=∫ x,x^j*r x ∂μ) :
    (∫ x,x^2*r x ∂μ) ≤ ∫ x,x^2*f x ∂μ := by
  let P : ℝ[X] := (X-C a)*(X-C b)
  have deg : P.natDegree=2 := by simp [P,natDegree_mul (monic_X_sub_C a).ne_zero
    (monic_X_sub_C b).ne_zero]
  have eq : r=fun x => if P.eval x<0 then 1 else 0 := by funext x; simpa [P] using hr x
  rw [eq] at ir same ⊢
  exact ((gaussian_interval_moment_identification μ 2).1 P
    ((monic_X_sub_C a).mul (monic_X_sub_C b)) deg ⟨by filter_upwards with x; split_ifs <;> norm_num,
      ir⟩ f ⟨hf,ifn⟩ same).1
