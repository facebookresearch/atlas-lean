/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.PsiTransform

/-! # Tests at the removable singularity and in the convergence half-plane -/

namespace MetaMathlibExt.Robin

example : DifferentiableAt ℂ psiCorrection 1 := (analytic_psiCorrection 1).differentiableAt

example : -logDeriv riemannZeta₁ 2 = 2 * tailMellin cutPsi 2 + psiCorrection 2 :=
  cutPsi_formula (by norm_num)

end MetaMathlibExt.Robin
