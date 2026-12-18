/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.QualityDisclosure
import Mathlib.Tactic

open MathlibExt.GameTheory.QualityDisclosure

-- Check the threshold including equality on independently chosen market parameters.
private noncomputable def market (penalty : ℝ) : Market := ⟨1/4, 5, 7, 2, 3, penalty⟩

example (s : ℝ) : (market s).IsEquilibrium false true false ↔ 7 ≤ s := by
  rw [(market s).equilibrium_iff] <;> norm_num [market]

-- A response to an unused report matters: buying after a low report makes refusing
-- after a high report unstable for the pooling seller, even with a very large penalty.
example : ¬ (market 100).IsEquilibrium true false true := by
  rw [(market 100).equilibrium_iff] <;> norm_num [market]
