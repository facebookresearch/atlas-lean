/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TransitiveUniformMinimum

import Mathlib.GroupTheory.Perm.Fin

open InformationTheory Finset

-- Applied to two positions, a uniform permutation sends the first to the second with mass half.
example : (∑ g : Equiv.Perm (Fin 2), if g • (0 : Fin 2) = 1 then (1:ℝ) else 0) /
    Fintype.card (Equiv.Perm (Fin 2)) = 1/2 := by
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using
    (transitive_uniform_minimum (G := Equiv.Perm (Fin 2)) (X := Fin 2)).2.1 0 1
