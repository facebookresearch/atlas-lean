/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoSiteNetFlipAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Marginalize over both the original bits and the independent flip indicators.
example :
    let E := fun (p : ℚ) (f : Bool → ℚ) => (1-p)*f false+p*f true
    let bit := fun (u : Bool) => if u then (1:ℤ) else 0
    let bin := fun p q r k => E p fun x => E q fun y => E r fun s => E r fun t =>
      if bit (x ^^ s)+bit (y ^^ t)-bit x-bit y=k then 1 else 0
    (∀ j : Fin 5,bin (1/2) (1/2) (3/8) ((j:ℤ)-2)=bin (1/10) (9/10) (5/8) ((j:ℤ)-2)) ∧
      bin (1/2) (1/2) (3/8) 2=9/256 := by
  intro E bit bin; constructor
  · intro j; fin_cases j <;> norm_num [bin,E,bit]
  · norm_num [bin,E,bit]
