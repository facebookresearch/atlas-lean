/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.DifferentialUniformity

/-! Tests for differential uniformity: the counts of small maps, the identity's normalization,
the parity of the uniformity, and that the identity on one bit is almost perfect nonlinear
while a constant map on two bits is not. -/

namespace CSLibExtTest.Crypto.SymmetricKey.DifferentialUniformity

open Cslib.Crypto.SymmetricKey

/-- On one bit the identity sends every input difference to itself, so the only nonzero row
has its single entry at $b = a$. -/
example : differentialCount (fun x : BitVec 1 => x) 1 1 = 2 := by decide

/-- And no input realizes a different output difference. -/
example : differentialCount (fun x : BitVec 1 => x) 1 0 = 0 := by decide

/-- The identity on one bit has differential uniformity $2$, which is $2^1$. -/
example : differentialUniformity (fun x : BitVec 1 => x) = 2 := by decide

/-- So it is almost perfect nonlinear, and it is a permutation. -/
example : IsAPNPermutation (fun x : BitVec 1 => x) :=
  ⟨show differentialUniformity (fun x : BitVec 1 => x) = 2 by decide, Function.bijective_id⟩

/-- The identity on two bits has differential uniformity $4$, not $2$: it is not almost
perfect nonlinear. -/
example : differentialUniformity (fun x : BitVec 2 => x) = 4 := by decide

example : ¬ IsAPN (fun x : BitVec 2 => x) := by
  show ¬ differentialUniformity (fun x : BitVec 2 => x) = 2
  decide

/-- A constant map has every input difference sending every input to the output difference
zero, so its uniformity is the whole input count. -/
example : differentialUniformity (fun _ : BitVec 2 => (0 : BitVec 2)) = 4 := by decide

/-- The normalization check of the page, for a general width. -/
example (n : ℕ) (hn : 1 ≤ n) : differentialUniformity (fun x : BitVec n => x) = 2 ^ n :=
  differentialUniformity_id hn

/-- The differential uniformity is even whenever there is a nonzero input difference. -/
example (n m : ℕ) (S : BitVec n → BitVec m) (hn : 1 ≤ n) :
    Even (differentialUniformity S) := even_differentialUniformity S hn

/-- With no nonzero input difference the maximum is over the empty set. -/
example (m : ℕ) (S : BitVec 0 → BitVec m) : differentialUniformity S = 0 := by
  have : (Finset.univ.erase (0 : BitVec 0)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    exact (Finset.mem_erase.mp ha).1 (Subsingleton.elim a 0)
  rw [differentialUniformity, this, Finset.sup_empty]
  rfl

/-- The table entry and the transition probability carry the same information. -/
example (n m : ℕ) (S : BitVec n → BitVec m) (a : BitVec n) (b : BitVec m) :
    differentialTransitionProb S a b = (differentialCount S a b : ℚ) / (2 : ℚ) ^ n :=
  differentialTransitionProb_eq_differentialCount_div S a b

end CSLibExtTest.Crypto.SymmetricKey.DifferentialUniformity
