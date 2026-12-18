/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MidpointDivergenceContraction

open InformationTheory

-- A common zero outside the supports need not be removed before applying the theorem.
example (p q : Bool → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :=
  (midpoint_divergence_contraction p q hp hq (t₀ := 1/2) (by constructor <;> norm_num)).2
