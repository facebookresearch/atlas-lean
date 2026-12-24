/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WithoutReplacementWalshCovariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (f g : BoolCube 2 → ℝ) (S T : Finset (Fin 2)) :
    let X := (univ : Finset (BoolCube 2)).powersetCard 4
    let a := fun A : Finset (BoolCube 2) => (∑ x∈A,f x*cubeChi 2 S x)/4
    let b := fun A : Finset (BoolCube 2) => (∑ x∈A,g x*cubeChi 2 T x)/4
    (𝔼 A∈X,(a A-boolFourierCoeff 2 f S)*(b A-boolFourierCoeff 2 g T))=0 := by
  simpa [card_boolCube] using (without_replacement_walsh_covariance f g S T 4
    (by decide) (by decide)).2.2
