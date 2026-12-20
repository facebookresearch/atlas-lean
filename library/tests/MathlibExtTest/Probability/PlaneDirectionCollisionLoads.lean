/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PlaneDirectionCollisionLoads
import Mathlib.Tactic

/-! # Collision loads by affine direction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23 and Proposition 3.24, p. 65; Problem 6.3(3), p. 204. Vadhan constructs affine maps on a finite field and asks about hash agreement as a code parameter. This planar family and its joint collision law are derived here. -/

open MathlibExt.Probability.PlaneDirectionCollisionLoads Finset
namespace PlaneDirectionCollisionLoadsTest
private abbrev F := ZMod 3
private def x (_ : Fin 3) : F × F := (0,0)
private def z : Fin 3 → F × F := ![(1,1),(2,2),(1,0)]
-- The first two edges have the same slope. The third is identified only by the extra
-- direction. Three marginal probabilities of 1/4 do not make independent collision tests.
example : direction (x 0) (z 0) = some 2 ∧ direction (x 1) (z 1) = some 2 ∧
    direction (x 2) (z 2) = none := by decide +kernel
example : load x z (fun _ ↦ 1) (some 2) = 2 ∧ load x z (fun _ ↦ 1) none = 1 := by
  have a : direction (x 0) (z 0) = some 2 := by decide +kernel
  have b : direction (x 1) (z 1) = some 2 := by decide +kernel
  have c : direction (x 2) (z 2) = none := by decide +kernel
  simp only [load,Fin.sum_univ_three,a,b,c]; norm_num
end PlaneDirectionCollisionLoadsTest
