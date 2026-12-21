/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.EpsteinZetaInvariance

/-! Tests for `MathlibExt.NumberTheory.QuadraticForms.EpsteinZetaInvariance`. -/

namespace EpsteinZetaInvarianceTest

#check @MetaMathlibExt.epsteinZeta_smul

-- `latticePerm` on the translation `[[1, 1], [0, 1]]`: `(m, n) ↦ (m + n, n)`.
example : MetaMathlibExt.latticePerm ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩ (1, 0) =
    (1, 0) := by
  simp [MetaMathlibExt.latticePerm, MetaMathlibExt.latticeMap]

example : MetaMathlibExt.latticePerm ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩ (0, 1) =
    (1, 1) := by
  simp [MetaMathlibExt.latticePerm, MetaMathlibExt.latticeMap]

end EpsteinZetaInvarianceTest
