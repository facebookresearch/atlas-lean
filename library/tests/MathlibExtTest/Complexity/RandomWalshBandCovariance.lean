/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomWalshBandCovariance
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example : let c := fun (r : BoolCube (Fintype.card (BoolCube 1))) S =>
      boolFourierCoeff 1 (fun x => cubeVal (r (Fintype.equivFin (BoolCube 1) x))) S
    (𝔼 r, (c r ∅)^2*(c r univ)^2)-(𝔼 r,(c r ∅)^2)*(𝔼 r,(c r univ)^2) = -1/4 := by
  have h := random_walsh_band_covariance 1 {∅} {univ}
  have ne : (∅ : Finset (Fin 1)) ≠ univ := by decide
  norm_num [ne] at h ⊢; exact h
