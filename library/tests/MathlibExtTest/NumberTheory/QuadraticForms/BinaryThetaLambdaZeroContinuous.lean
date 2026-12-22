/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.BinaryThetaLambdaZeroContinuous

/-! Tests for `MathlibExt.NumberTheory.QuadraticForms.BinaryThetaLambdaZeroContinuous`. -/

open MetaMathlibExt

namespace BinaryThetaLambdaZeroContinuousTest

#check @binaryThetaFEPair_Λ₀_eq
#check @continuousOn_binaryThetaΛ₀

/-- `w ↦ Λ₀(w, s)` is continuous on the upper half-plane. -/
example (s : ℂ) : ContinuousOn (fun w => binaryThetaΛ₀ w s) {w : ℂ | 0 < w.im} :=
  continuousOn_binaryThetaΛ₀ s

end BinaryThetaLambdaZeroContinuousTest
