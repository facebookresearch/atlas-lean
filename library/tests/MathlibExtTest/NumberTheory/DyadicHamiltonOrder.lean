/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicHamiltonOrder

#print axioms Quaternion.dyadic_norm_integral_iff

example : ∃ n : ℤ_[2], Quaternion.normSq (⟨1/2,1/2,1/2,1/2⟩ : Quaternion ℚ_[2]) = n :=
  (Quaternion.dyadic_norm_integral_iff _).2 ⟨0,0,0,1,by norm_num⟩
