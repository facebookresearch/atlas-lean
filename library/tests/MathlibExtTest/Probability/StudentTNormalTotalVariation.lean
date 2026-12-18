/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StudentTNormalTotalVariation

/-!
# The Student to normal bound at four degrees of freedom
-/

open MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted in
example : tvStudentNormal 4 < pinelisConstant / 4 :=
  tvStudentNormalUpperBound_holds 4 le_rfl
