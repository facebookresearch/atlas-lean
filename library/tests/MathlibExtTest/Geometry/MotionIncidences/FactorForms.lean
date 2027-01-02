/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.FactorForms

/-! # Nonzero constant forms are units -/

namespace MathlibExt.Geometry.MotionIncidences

example {F : MvPolynomial (Fin 4) ℝ} (hF : F.IsHomogeneous 0) (hf : F ≠ 0) :
    IsUnit F := by
  by_contra hn
  exact (degree_pos hf hn).ne (hF.totalDegree hf).symm

end MathlibExt.Geometry.MotionIncidences
