/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Coincident cyclotomic extensions over a real quadratic field

The intersection formula over the rationals need not hold after changing the base field.
Over the real quadratic field of radicand three, a primitive cube root and a primitive
fourth root generate the same proper extension.

## References

* K. Conrad, *Cyclotomic extensions*, Example 3.1, p. 6,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>.
-/

namespace CyclotomicField

open IntermediateField Complex
open scoped IntermediateField

/-- **Coincident third and fourth cyclotomic extensions over $\mathbb Q(\sqrt3)$.**
The cube root $w=(-1+i\sqrt3)/2$ is primitive. Over $K=\mathbb Q(\sqrt3)$ it generates
$K(i)$, and this extension is strictly larger than $K$.

Source: K. Conrad, *Cyclotomic extensions*, Example 3.1, p. 6,
<https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>. -/
public theorem third_fourth_over_sqrt_three :
    let s : ℂ := (Real.sqrt 3 : ℝ)
    let w := (-1 + I * s) / 2
    let K := ℚ⟮s⟯
    IsPrimitiveRoot w 3 ∧ IsPrimitiveRoot I 4 ∧ K ⊔ ℚ⟮w⟯ = K ⊔ ℚ⟮I⟯ ∧ K < K ⊔ ℚ⟮I⟯ := by
  let s : ℂ := (Real.sqrt 3 : ℝ)
  let w := (-1 + I * s) / 2
  let K := ℚ⟮s⟯
  change IsPrimitiveRoot w 3 ∧ IsPrimitiveRoot I 4 ∧ K ⊔ ℚ⟮w⟯ = K ⊔ ℚ⟮I⟯ ∧ K < K ⊔ ℚ⟮I⟯
  have hs : s ^ 2 = 3 := by dsimp only [s]; exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  have hw : w ^ 2 + w + 1 = 0 := by
    dsimp only [w]; linear_combination s^2 / 4 * I_sq - hs / 4
  have hw3 : w ^ 3 = 1 := by linear_combination (w-1)*hw
  have hw1 : w ≠ 1 := by intro h; rw [h] at hw; norm_num at hw
  have hprim : IsPrimitiveRoot w 3 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hd := orderOf_dvd_of_pow_eq_one hw3
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact False.elim (hw1 (orderOf_eq_one_iff.mp h))
    · exact h
  have hsK : s ∈ K := mem_adjoin_simple_self ℚ _
  refine ⟨hprim, isPrimitiveRoot_I, le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_),
    lt_of_le_of_ne le_sup_left ?_⟩
  · apply adjoin_simple_le_iff.mpr
    let E := K ⊔ ℚ⟮I⟯
    exact E.div_mem (E.add_mem (E.neg_mem E.one_mem) (E.mul_mem
      ((show ℚ⟮I⟯ ≤ E from le_sup_right) (mem_adjoin_simple_self ℚ _))
      ((show K ≤ E from le_sup_left) hsK))) (E.natCast_mem 2)
  · apply adjoin_simple_le_iff.mpr
    let E := K ⊔ ℚ⟮w⟯
    have hE : (2*w+1)/s ∈ E := E.div_mem (E.add_mem (E.mul_mem (E.natCast_mem 2)
      ((show ℚ⟮w⟯ ≤ E from le_sup_right) (mem_adjoin_simple_self ℚ _))) E.one_mem)
      ((show K ≤ E from le_sup_left) hsK)
    have hn : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    convert hE using 1; dsimp only [w]; field_simp; ring
  · intro he
    let R := (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange
    have hR : K ≤ R := adjoin_simple_le_iff.mpr ⟨Real.sqrt 3, rfl⟩
    have hI : I ∈ K ⊔ ℚ⟮I⟯ := (show ℚ⟮I⟯ ≤ K ⊔ ℚ⟮I⟯ from le_sup_right)
      (mem_adjoin_simple_self ℚ _)
    rw [← he] at hI; obtain ⟨r,hr⟩ := hR hI
    have hh := congrArg Complex.im hr; change (r : ℂ).im = I.im at hh; simp at hh

end CyclotomicField
