/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExtrapolationEndpointDesign
import Mathlib.Tactic

open Finset InformationTheory

-- With centred pairwise uncorrelated errors of variance one and real approximate-design weights,
-- extrapolating to 3 at the minimum possible scaled variance 9 forces exactly two thirds
-- of the measurement budget onto the right endpoint, even with duplicated sites.
example {I : Type*} [Fintype I] (p x c : I → ℝ) (hp : ∀ i, 0 < p i)
    (bound : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (mass : ∑ i, p i = 1)
    (mean : ∑ i, p i * c i = 1) (slope : ∑ i, p i * c i * x i = 3)
    (efficient : ∑ i, p i * (c i)^2 = 9) :
    (∑ i, if x i = 1 then p i else 0) = 2 / 3 := by
  have h := extrapolation_endpoint_design p x c 3 (by norm_num) hp bound mass mean slope
  exact (h.2.2.2.1 (efficient.trans (by norm_num))).trans (by norm_num)
