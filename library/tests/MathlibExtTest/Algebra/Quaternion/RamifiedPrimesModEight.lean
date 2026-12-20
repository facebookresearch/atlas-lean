/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.RamifiedPrimesModEight

/-!
# Tests for ramified primes of quaternion algebras by classes modulo eight
-/

set_option autoImplicit false

@[expose] public section

namespace RamifiedPrimesModEightTest

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- $3 \in \Delta_{3,3}$. -/
example : (⟨3, Nat.prime_three⟩ : Nat.Primes) ∈ Rat.quaternionRamifiedPrimes 3 3 :=
  (Set.ext_iff.1 Rat.quaternionRamifiedPrimes_three_three _).2 (Or.inr rfl)

/-- $5 \in \Delta_{2,5}$. -/
example : (⟨5, by decide⟩ : Nat.Primes) ∈ Rat.quaternionRamifiedPrimes 2 5 :=
  (Set.ext_iff.1 Rat.quaternionRamifiedPrimes_two_five _).2 (Or.inr rfl)

/-- $3 \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$, and $3 \in \mathbb{P}^{[3]}(3) =
\Delta_{-1,-3} \cap \Delta_{2,-3}$. -/
example : (⟨3, Nat.prime_three⟩ : Nat.Primes) ∈
    Rat.quaternionRamifiedPrimes (-1) (-3) ∩ Rat.quaternionRamifiedPrimes 2 (-3) := by
  have h : Rat.ModEightTwoAdic 3 3 := by norm_num [Rat.ModEightTwoAdic]
  refine (Set.ext_iff.1 (Rat.quaternionRamifiedPrimes_modEight_three h) _).2 ⟨?_, rfl⟩
  change Odd (padicValRat 3 3)
  rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.self (by norm_num)]
  exact odd_one

/-- $2 \notin \Delta_{-2,-5} \cap \Delta_{2,-5}$, as $5 \equiv 5 \pmod{8\mathbb{Z}_{(2)}}$. -/
example : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∉
    Rat.quaternionRamifiedPrimes (-2) (-5) ∩ Rat.quaternionRamifiedPrimes 2 (-5) :=
  Rat.two_notMem_quaternionRamifiedPrimes_modEight_five (by norm_num [Rat.ModEightTwoAdic])

/-- $p = 17$, $q = 3$: $17 \equiv 2$ is not a square modulo $3$, so
$\Delta_{-34,3} \cap \Delta_{34,3} = \{17\}$. -/
example : Rat.quaternionRamifiedPrimes (-2 * 17) 3 ∩ Rat.quaternionRamifiedPrimes (2 * 17) 3 =
    {⟨17, by decide⟩} := by
  have h := Rat.quaternionRamifiedPrimes_neg_two_mul_inter_two_mul ⟨17, by decide⟩
    ⟨3, Nat.prime_three⟩ (by decide) (by decide) (by unfold IsSquare; decide)
  exact_mod_cast h

/-- $3 \in \mathbb{P}^{[11]}(3)$: membership tests the class modulo $8$, and
$3 \equiv 11 \pmod 8$. -/
example : (⟨3, Nat.prime_three⟩ : Nat.Primes) ∈ Rat.oddValuationPrimesMod 11 3 := by
  refine Rat.mem_oddValuationPrimesMod.2 ⟨?_, by decide⟩
  change Odd (padicValRat 3 3)
  rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.self (by norm_num)]
  exact odd_one

#check @Rat.oddValuationPrimes
#check @Rat.oddValuationPrimesMod
#check @Rat.ModEightTwoAdic
#check @Rat.mem_oddValuationPrimesMod
#check @Rat.quaternionRamifiedPrimes_three_three
#check @Rat.quaternionRamifiedPrimes_two_five
#check @Rat.quaternionRamifiedPrimes_three_three_inter_two_five
#check @Rat.quaternionRamifiedPrimes_modEight_three_diff_two
#check @Rat.quaternionRamifiedPrimes_modEight_five_diff_two
#check @Rat.quaternionRamifiedPrimes_modEight_seven_diff_two
#check @Rat.two_notMem_quaternionRamifiedPrimes_modEight_three
#check @Rat.two_notMem_quaternionRamifiedPrimes_modEight_five
#check @Rat.two_notMem_quaternionRamifiedPrimes_modEight_seven
#check @Rat.quaternionRamifiedPrimes_modEight_three
#check @Rat.quaternionRamifiedPrimes_modEight_five
#check @Rat.quaternionRamifiedPrimes_modEight_seven
#check @Rat.two_notMem_quaternionRamifiedPrimes_neg_two_mul
#check @Rat.quaternionRamifiedPrimes_neg_two_mul_inter_two_mul

end RamifiedPrimesModEightTest
