/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitiveTwoRowMinorsDetOneReconstruction

open MetaMathlibExt Matrix
open scoped MatrixGroups

example (M N : Matrix (Fin 2) (Fin 4) ℤ)
    (h : Ideal.span (Set.range (fun s : Fin 4 × Fin 4 ↦
      M 0 s.1 * M 1 s.2 - M 0 s.2 * M 1 s.1)) = ⊤)
    (e : ∀ i j, M 0 i * M 1 j - M 0 j * M 1 i = N 0 i * N 1 j - N 0 j * N 1 i) :
    ∃ A : SL(2, ℤ), N = (A : Matrix _ _ ℤ) * M :=
  primitive_two_row_minors_det_one_reconstruction 4 M N h e
