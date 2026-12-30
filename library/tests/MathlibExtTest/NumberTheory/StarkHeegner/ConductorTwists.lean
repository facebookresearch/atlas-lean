/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.StarkHeegner.EpsteinProduct
import MathlibExt.NumberTheory.StarkHeegner.TwistNormalization
import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank

/-!
# The conductor twists at discriminant $-163$

Check the character sum on ordinary and exceptional rows, exhibit two distinct primitive forms
for the negative twist $-3423$, and specialize both the Dirichlet limit and the lattice product.
-/

namespace MathlibExtTest.StarkHeegner

open MetaMathlibExt MetaMathlibExt.StarkHeegner Filter
open scoped Topology Real

private theorem three_row_sums : rowCharacterSum 41 21 1 = 1 ∧ rowCharacterSum 41 21 3 = -2 ∧
    rowCharacterSum 41 21 21 = 12 := by
  have h := row_character_sum_two_primes (m := 7) (c := 41) (Or.inl rfl) (by decide) (by decide)
  norm_num [h]

private theorem twist_not_class_one : 1 < gaussClassNumber (-3423) := by
  rw [← card_primitiveReducedForms, Finset.one_lt_card]
  refine ⟨(1, 1, 856), mem_primitiveReducedForms.mpr ?_,
    (2, 1, 428), mem_primitiveReducedForms.mpr ?_, by decide⟩ <;>
    norm_num [BinaryQuadraticForm.IsGaussReduced_iff, discrim]

private theorem negative_limit_at_163 :
    Tendsto (fun t : ℝ ↦ LSeries (fun n ↦ (kroneckerSym (-3423) n : ℂ)) t)
    (𝓝[>] 1) (𝓝 ((Real.pi * gaussClassNumber (-3423) / (Real.sqrt 21 * Real.sqrt 163) : ℝ) : ℂ)) :=
  negative_twist_limit (k := 21) (p := 163) (Or.inl rfl) (by decide +kernel) (by decide) (by decide)

private theorem lattice_product_at_two :
    HasSum (fun z : ℤ × ℤ ↦ let Q := z.1 ^ 2 + z.1 * z.2 + 41 * z.2 ^ 2
      if Q = 0 then 0 else (jacobiSym Q 21 : ℂ) / 2 / (Q : ℂ) ^ (2 : ℂ))
    (LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) 21 : ℂ)) 2 *
      LSeries (fun n ↦ (kroneckerSym (-3423) n : ℂ)) 2) := by
  have hD : IsFundamentalDiscriminant (1 - 4 * (41 : ℤ)) := Or.inl
    ⟨Int.squarefree_natAbs.mp (show Squarefree 163 from
      (show Nat.Prime 163 by decide +kernel).squarefree), by decide⟩
  exact principal_twisted_epstein_product (c := 41) (by decide) (Or.inl rfl) hD
    (by decide +kernel) (by norm_num)

end MathlibExtTest.StarkHeegner
