/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicTwist
public import MathlibExt.AlgebraicGeometry.Internal.MotivicMultiple
public import Mathlib.LinearAlgebra.Lagrange

/-!
# A simple twist with four prescribed finite branch values

One root is zero. The other three are distinct and nonzero. At infinity the extra factor
of the fifth power of the local parameter changes the pole of order four to a simple zero.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial Elliptic WithZero

variable {k K : Type} [Field k] [Field K] [Algebra k K] {v : DV K}

/-- Evaluating the nodal polynomial of the four values `r` gives `four r t`. -/
theorem aeval_nodal_four (r : Fin 4 → k) (t : K) :
    aeval t (Lagrange.nodal Finset.univ r) = four r t := by
  simp only [Lagrange.nodal, four, map_prod, map_sub, aeval_X, aeval_C]

/-- The nodal polynomial of four distinct values starting at zero is a simple twist. -/
theorem nodal_simple {r : Fin 4 → k} (hr : Function.Injective r) (hz : r 0 = 0) :
    SimpleTwist (Lagrange.nodal Finset.univ r) := by
  let p := Lagrange.nodal (Finset.univ.erase (0 : Fin 4)) r
  have h : Lagrange.nodal Finset.univ r = X * p := by
    rw [Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ (0 : Fin 4)), hz, map_zero, sub_zero]
  have hp : p.eval 0 ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro j hj
    rw [← hz]
    exact hr.ne (Finset.mem_erase.mp hj).1.symm
  refine ⟨Lagrange.nodal_monic, ?_, ?_⟩
  · rw [h, coeff_zero_eq_eval_zero, eval_mul, eval_X, zero_mul]
  · rw [h, coeff_X_mul, coeff_zero_eq_eval_zero]
    exact hp

/-- Four distinct elements with the first at zero exist over any infinite field. -/
theorem choose_four (k : Type) [Field k] [Infinite k] :
    ∃ r : Fin 4 → k, Function.Injective r ∧ r 0 = 0 ∧
      SimpleTwist (Lagrange.nodal Finset.univ r) := by
  let f := Infinite.natEmbedding k
  let r := fun i : Fin 4 => f i.val - f 0
  have hr : Function.Injective r := by
    intro i j h
    exact Fin.ext (f.injective (sub_left_inj.mp h))
  have hz : r 0 = 0 := sub_self _
  exact ⟨r, hr, hz, nodal_simple hr hz⟩

/-- The polynomial `X⁴+X` is a simple twist in every characteristic. -/
theorem wild_simple (k : Type) [Field k] : SimpleTwist (X ^ 4 + X : k[X]) := by
  have hdeg : (X : k[X]).degree < (X ^ 4 : k[X]).degree := by
    rw [degree_X, degree_X_pow]; norm_num
  refine ⟨(monic_X_pow 4).add_of_left hdeg, ?_, ?_⟩ <;> simp [coeff_X_pow]

/-- For injective `r` and `v` trivial on `k`, if `v (t - algebraMap k K (r j)) < 1` then `four r t`
has the same value as this difference. -/
theorem four_at_root (hv : TrivialOn k v) {r : Fin 4 → k} (hr : Function.Injective r)
    {t : K} {j : Fin 4} (ht : v (t - algebraMap k K (r j)) < 1) :
    v (four r t) = v (t - algebraMap k K (r j)) := by
  let i := algebraMap k K
  rw [four, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have he : (∏ l ∈ Finset.univ.erase j, v (t - i (r l))) = 1 := by
    apply Finset.prod_eq_one
    intro l hl
    have hn : r j - r l ≠ 0 := sub_ne_zero.mpr (hr.ne (Finset.mem_erase.mp hl).1.symm)
    have hu : v (i (r j) - i (r l)) = 1 := by rw [← map_sub]; exact hv.eq_one _ hn
    rw [show t - i (r l) = t - i (r j) + (i (r j) - i (r l)) by ring,
      v.map_add_eq_of_lt_right (ht.trans_eq hu.symm), hu]
  exact (congrArg (v (t - i (r j)) * ·) he).trans (mul_one _)

/-- After normalising at infinity the local parameter has the same order as the twist. -/
theorem four_at_infinity (hv : TrivialOn k v) (r : Fin 4 → k) {t : K}
    (ht : 1 < v t) : v (four r t * (t⁻¹) ^ 5) = v t⁻¹ := by
  have he (j : Fin 4) : v (t - algebraMap k K (r j)) = v t := by
    apply v.map_sub_eq_of_lt_left
    apply lt_of_le_of_lt _ ht
    exact Valuation.IsTrivialOn.valuation_algebraMap_le_one v (r j)
  have hn : v t ≠ 0 := (zero_lt_one.trans ht).ne'
  rw [map_mul, four, map_prod, map_pow, map_inv₀]
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show 5 = 4 + 1 from rfl, pow_succ (v t)⁻¹, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hn, one_pow, one_mul]

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
