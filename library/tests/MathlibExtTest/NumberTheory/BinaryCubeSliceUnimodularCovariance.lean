/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinaryCubeSliceUnimodularCovariance

open MetaMathlibExt Matrix
open scoped MatrixGroups

example (t : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ)
    (h : Ideal.span (Set.range (fun v : Fin 2 × Fin 2 × Fin 2 ↦ t v.1 v.2.1 v.2.2)) = ⊤) :
    let F (c : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (x y : ℤ) :=
      -(Matrix.of fun i j ↦ x * c 0 i j + y * c 1 i j).det
    let D (f : ℤ → ℤ → ℤ) := (f 1 1 - f 1 0 - f 0 1) ^ 2 - 4 * f 1 0 * f 0 1
    D (F t) = D (F fun k i j ↦ t i j k) :=
  (binary_cube_slice_unimodular_covariance t h 1).1
