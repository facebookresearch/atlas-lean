/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlgebraicIntegers

namespace MathlibExtTest.NumberTheory.AlgebraicIntegers

open MathlibExt.NumberTheory.AlgebraicIntegersWanted.AlgebraicIntegers

example : lambda_SSS < 19 / 10 :=
  theorem_1_1.trans (by norm_num)

end MathlibExtTest.NumberTheory.AlgebraicIntegers
