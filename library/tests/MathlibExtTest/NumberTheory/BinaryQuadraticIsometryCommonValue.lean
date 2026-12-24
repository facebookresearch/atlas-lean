/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinaryQuadraticIsometryCommonValue

open MetaMathlibExt Matrix

example {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a c A C : K) (h : a * c ≠ 0)
    (H : A * C ≠ 0) (e : ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ,
      P.val.transpose * !![a, 0; 0, c] * P.val = !![A, 0; 0, C]) :
    ∃ s : K, s ≠ 0 ∧ A * C = a * c * s ^ 2 := by
  simpa using ((binary_quadratic_isometry_common_value h2 a 0 c A 0 C
    (by simpa using h) (by simpa using H)).mp e).1
