/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SymmetricInformationAdditivity

open InformationTheory

-- The identical marginal observation spaces need not have independent outputs.
example (p : Bool → ℝ) (W : Bool → Bool → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hW : ∀ x y, 0 < W x y) (h : ∀ x, ∑ y, W x y = 1) :=
  (symmetric_information_additivity p W W hp hs hW hW h h).2
