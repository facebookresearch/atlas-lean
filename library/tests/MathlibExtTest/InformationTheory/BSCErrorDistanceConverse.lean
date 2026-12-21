/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.InformationTheory.BSCErrorDistanceConverse

/-! # Sharp one-bit bound and the noiseless exception -/

namespace MathlibExtTest.InformationTheory.BSCErrorDistanceConverse

open MathlibExt.InformationTheory.BSCErrorDistanceConverse Finset

-- For two one-bit words and the identity decoder, each error is exactly p. The sum is 2p,
-- so the pairwise lower bound is attained for all crossover probabilities up to 1/2.
example (p : unitInterval) (a : Bool) :
    errorProb p (fun (b : Bool) (_ : Fin 1) ↦ b) (fun y ↦ y 0) a = p := by
  rw [error_sum]
  let e := Equiv.funUnique (Fin 1) Bool
  rw [← e.symm.sum_comp]
  cases a <;> simp [e, bitMass]

-- Over a noiseless channel, use just the first coordinate to encode one bit, for any n+1.
-- The distance remains one while both error probabilities vanish at every length.
private def first (n : ℕ) (b : Bool) (i : Fin (n + 1)) : Bool := if i = 0 then b else false

example (n : ℕ) : hammingDist (first n false) (first n true) = 1 ∧
    ∀ a, errorProb 0 (first n) (fun y ↦ y 0) a = 0 := by
  constructor
  · change (univ.filter fun i ↦ first n false i ≠ first n true i).card = 1
    have h : (univ.filter fun i ↦ first n false i ≠ first n true i) = {0} := by
      ext i
      by_cases hi : i = 0 <;> simp [first, hi]
    simp [h]
  · intro a
    rw [error_sum]
    apply sum_eq_zero
    intro y _
    split_ifs with hy
    · apply prod_eq_zero (mem_univ (0 : Fin (n + 1)))
      simp [bitMass, first, Ne.symm hy]
    · rfl

end MathlibExtTest.InformationTheory.BSCErrorDistanceConverse
