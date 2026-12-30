/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.LayerProducts

/-! # Empty product and a layer of size one -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example {m : ℕ} (β α : Fin m → ℝ) (b J : ℕ) (L t : ℝ) :
    layerProduct β α b L J J t = 1 := by simp [layerProduct]

example {m : ℕ} (β α : Fin m → ℝ) (L t : ℝ) :
    layerPower β α 1 L 0 0 t = layerValue β α 1 L 0 0 t := by
  simp [layerPower, blockSize]

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
