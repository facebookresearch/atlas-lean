/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SignedMatchingMoment
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Full sign-table checks for matching moments

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Algorithm 2.7, p. 16, gives a decision identity. These
weighted and unweighted histograms are separate calculations of signed determinants.
-/

open Matrix Finset MathlibExt.Combinatorics.SignedMatchingMoment

namespace MathlibExtTest.SignedMatchingMoment

/-- **All 512 signings of the complete three-by-three graph.** Exactly 320 determinants
vanish, and the remaining 192 have square sixteen. The empirical mean of the squared
determinant is six, the number of perfect matchings. Its second moment is 96.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Algorithm 2.7, p. 16, associates permutations with terms.
The exact frequencies after replacing each variable by a fair sign are computed here. -/
public theorem complete_three :
    let Y (s : Fin 3 × Fin 3 → Bool) := (signed (Matrix.of fun _ _ ↦ (1 : ℤ)) s).det ^ 2
    (univ.filter fun s ↦ Y s = 0).card = 320 ∧ (univ.filter fun s ↦ Y s = 16).card = 192 ∧
      (∑ s, Y s) = 512 * 6 ∧ (∑ s, Y s ^ 2) = 512 * 96 := by
  intro Y; dsimp only [Y]; simp only [Matrix.det_fin_three, signed, Matrix.of_apply, mul_one]
  decide +kernel

/-- **Negative weights are squared entrywise.** For the integer matrix with rows $(1,2)$
and $(-3,4)$, exactly eight of sixteen squared determinants are four and eight are one
hundred. Their mean is 52, the sum $1^2·4^2+2^2·(-3)^2$, not the unweighted count two.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Algorithm 2.7, p. 16, concerns unweighted feasibility.
The full weighted sign-table computation here tests the entrywise-square convention. -/
public theorem weighted_two :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; -3, 4]
    let Y (s : Fin 2 × Fin 2 → Bool) := (signed A s).det ^ 2
    (univ.filter fun s ↦ Y s = 4).card = 8 ∧ (univ.filter fun s ↦ Y s = 100).card = 8 ∧
      (∑ s, Y s) = 16 * 52 := by
  intro A Y; dsimp only [Y]; simp only [Matrix.det_fin_two]; decide +kernel

end MathlibExtTest.SignedMatchingMoment
