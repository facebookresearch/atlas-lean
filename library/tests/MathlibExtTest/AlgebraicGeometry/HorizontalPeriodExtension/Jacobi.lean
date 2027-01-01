/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Jacobi

/-! # Determinant in size one -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

example (v : Fin 1 → Fin 1 → ℂ) : rowDet v = v 0 0 :=
  Matrix.det_fin_one (Matrix.of v)

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
