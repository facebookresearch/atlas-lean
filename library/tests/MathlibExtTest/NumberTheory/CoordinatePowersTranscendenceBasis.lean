/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CoordinatePowersTranscendenceBasis

import Mathlib.LinearAlgebra.Matrix.Notation
open MetaMathlibExt MvPolynomial

example (K : Type*) [Field K] :
    IsTranscendenceBasis K (fun i : Fin 3 ↦ (algebraMap (MvPolynomial (Fin 3) K)
      (FractionRing (MvPolynomial (Fin 3) K)) (X i)) ^ (![5, 3, 4] i : ℕ)) :=
  coordinate_powers_transcendence_basis K 3 ![5, 3, 4] (by decide)
