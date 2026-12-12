/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RiffleSeparation
import Mathlib.Tactic

/-! # Finite decks and the binary separation window -/

noncomputable section
open MathlibExt.Probability.RiffleShuffle MetaMathlibExt Finset Filter Real
open scoped Topology
namespace MathlibExtTest.RiffleSeparation

-- If there are too few labels the reverse deck is impossible. Uniform puts positive
-- mass there, so separation is exactly one even though the shuffle can preserve order.
example : separationDistance (inverseLaw 3 2) (PMF.uniformFintype _) = 1 ∧
    pmfReal (inverseLaw 3 2) Fin.revPerm = 0 := by
  rw [separation_exact, (reverse_least 3 2).1]; norm_num [Nat.descFactorial, Nat.choose]

-- Two fair bits per card give 64 histories. Exactly four tie-free histories give
-- each specified ordering, but 40 of the 64 histories have collisions.
example (σ : Equiv.Perm (Fin 3)) :
    (PMF.uniformFintype (Fin 3 → Fin 4)).toMeasure.real
        {f | Function.Injective f ∧ Tuple.sort f = σ} = 1 / 16 ∧
    separationDistance ((PMF.uniformFintype (Fin 3 → Fin 2 → Fin 2)).map (binaryPasses 2))
      (PMF.uniformFintype _) = 5 / 8 := by
  rw [tie_free_mass, binary_law, separation_exact]; norm_num [Nat.choose, Nat.descFactorial]

-- An independent finite enumeration of the 64 label histories checks the birthday
-- interpretation without evaluating a noncomputable PMF or relying on the formula.
example : (univ.filter fun f : Fin 3 → Fin 4 ↦ ¬ Function.Injective f).card = 40 := by decide +kernel

example : separationDistance (inverseLaw 0 1) (PMF.uniformFintype _) = 0 ∧
    separationDistance (inverseLaw 1 1) (PMF.uniformFintype _) = 0 := by
  rw [separation_exact, separation_exact]; norm_num [Nat.descFactorial]

-- The last bit is most significant. Cards 0 and 2 receive the same full label and
-- must stay in that order. Reversing the bit significance gives a different deck.
private def bits : Fin 3 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0], ![0, 1]]
private def pass₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private def pass₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
example : binaryPasses 2 bits = Equiv.swap 0 1 := by
  have pass1 : binaryPasses 1 (fun i ↦ Fin.init (bits i)) = pass₁ := by
    rw [binaryPasses, binaryPasses, one_mul]; symm; apply Tuple.eq_sort_iff.mpr
    constructor <;> first | decide +kernel | unfold IsStable; decide +kernel
  rw [binaryPasses, pass1]
  have pass2 : Tuple.sort (fun j ↦ bits (pass₁ j) (Fin.last 1)) = pass₂ := by
    symm; apply Tuple.eq_sort_iff.mpr
    constructor <;> first | decide +kernel | unfold IsStable; decide +kernel
  rw [pass2]; decide +kernel

-- In the integer-round window n = 2^k, t = 2k+1, n² / 2^t is identically one half;
-- hence separation tends neither to zero nor one.
example : Tendsto (fun k : ℕ ↦ separationDistance
    ((PMF.uniformFintype (Fin (2 ^ k) → Fin (2 * k + 1) → Fin 2)).map (binaryPasses (2 * k + 1)))
    (PMF.uniformFintype _)) atTop (𝓝 (1 - exp (-(1 / 4 : ℝ)))) := by
  have h := binary_profile (fun k ↦ 2 ^ k) (fun k ↦ 2 * k + 1) (L := 1 / 2)
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))) (by
      apply (tendsto_const_nhds (x := (1 / 2 : ℝ)) (f := atTop)).congr
      intro k; push_cast; rw [pow_add, pow_one, mul_comm 2 k, pow_mul]; field_simp)
  convert! h using 1; norm_num

end MathlibExtTest.RiffleSeparation
