/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.MotionLines

/-! # The zero pair and determination of the second point at infinity -/

namespace MathlibExt.Geometry.MotionIncidences

local notation "P" => EuclideanSpace ℝ (Fin 2)

example : (![0, 0, 0, 1] : Fin 4 → ℝ) ∈ (motion 0 0).val := by
  simpa [intercept] using (generators 0 0).1

example (p q q' : P) (h : slope p q ∈ (motion p q').val) : q = q' := by
  apply unique_second _ (generators p q).2 h
  intro he
  have := congrFun he 2
  simp [slope] at this

end MathlibExt.Geometry.MotionIncidences
