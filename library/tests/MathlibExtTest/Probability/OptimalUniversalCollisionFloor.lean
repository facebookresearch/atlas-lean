/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalUniversalCollisionFloor
import Mathlib.Tactic

/-! # Collision floor for finite hash families

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and pp. 66–67. Vadhan defines pairwise independence and uses a collision upper bound for static hashing. The lower bound on the sum of pairwise collision probabilities for arbitrary finite families, and the pairwise collision probability of a permuted balanced table, are proved here. -/

open MathlibExt.Probability.OptimalUniversalCollisionFloor Finset Equiv
namespace OptimalUniversalCollisionFloorTest

-- Five keys in two buckets of sizes 2,3 have 2+6=8 collisions in 20 ordered distinct pairs.
private def table (i : Fin 5) : Bool := decide (i.val < 2)
private lemma occ (y : Bool) : count table y = 2 ∨ count table y = 2+1 := by
  revert y; decide +kernel
example (a b : Fin 5) (h : a ≠ b) :
    pair (fun _ : Perm (Fin 5) ↦ (Fintype.card (Perm (Fin 5)) : ℝ)⁻¹)
      (fun σ x ↦ table (σ x)) a b = 2/5 := by
  have H := symmetric table 2 occ a b h
  norm_num only [Fintype.card_fin,Fintype.card_bool,Nat.cast_ofNat] at H; linarith

-- Collapsing one extra key into the bigger bucket (sizes 1,4) now gives 12 collisions.
example : ∑ i : Fin 5, ∑ j : Fin 5, (if i ≠ j ∧ (i.val=0 ↔ j.val=0) then 1 else 0) = 12 := by
  decide +kernel

end OptimalUniversalCollisionFloorTest
