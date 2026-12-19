/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.TriangularGapEncoder

open InformationTheory Matrix

-- With no lower cross-couplings, the gap block is the identity even if the upper B block is not.
example (s p q : Fin 2 → ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ) :=
  triangular_gap_encoder (1 : Matrix (Fin 2) (Fin 2) ℚ) B 1 0 1 0 (by simp) s (by simp) p q
