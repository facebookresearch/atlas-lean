/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Sqrt103KroneckerBoundAndOptimalIntegralTranslation

open MetaMathlibExt

example : let s := Real.sqrt 103
    (1+|s|)*(1+|-s|)-(1+|s-10|)*(1+|-s-10|)=100 := by
  simpa using sqrt_103_kronecker_bound_and_optimal_integral_translation.2.2.1
