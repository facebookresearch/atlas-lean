/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.McKendrickDelayDerivativeBound

/-!
# Derivative bound at a positive mature population: tests

The theorem in the form stated for the model, and two consequences at a positive state under the
theorem's hypotheses: the relative rate of change `x'(t) / x(t)` exceeds `-γmax`, and the mature
population is increasing there when `γmax ≤ 0`.
-/

namespace DomainsTest.Biology.Physiology.McKendrickDelayDerivativeBound

open MeasureTheory
open WantedExt.Biology.McKendrickMaturationWanted
open Domains.Biology.Physiology.McKendrickDelayDerivativeBound

variable (p : Parameters) (hp : AdmissibleParameters p) (hF : ∀ u v, 0 < u → 0 < p.F (u, v))
  (hγ : ∀ u, p.γ u < p.γmax) {T t : ℝ} (ht₀ : p.t₀ < t) (htT : t < T) {x : ℝ → ℝ}
  (hcont : ContinuousOn x (Set.Iio T))
  (hint : IntegrableOn (delayKernel p x t) (Set.Ici 0) volume)
  (hx : HasDerivAt x (p.F (x t, delayInflux p x t) - p.γ (x t) * x t) t) (hpos : 0 < x t)
include hp hF hγ ht₀ htT hcont hint hx hpos

-- The theorem, in the form stated for the model.
example : -p.γmax * x t < deriv x t :=
  neg_γmax_mul_lt_deriv_of_pos p hp hF hγ ht₀ htT hcont hint hx hpos

-- The relative rate of change at a positive state exceeds `-γmax`.
example : -p.γmax < deriv x t / x t := by
  rw [lt_div_iff₀ hpos]
  exact neg_γmax_mul_lt_deriv_of_pos p hp hF hγ ht₀ htT hcont hint hx hpos

-- When `γmax ≤ 0`, the mature population is increasing at a positive state.
example (hmax : p.γmax ≤ 0) : 0 < deriv x t := by
  have h := neg_γmax_mul_lt_deriv_of_pos p hp hF hγ ht₀ htT hcont hint hx hpos
  nlinarith

end DomainsTest.Biology.Physiology.McKendrickDelayDerivativeBound
