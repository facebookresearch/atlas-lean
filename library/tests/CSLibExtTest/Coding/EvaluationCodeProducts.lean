/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.EvaluationCodeProducts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Product spans can require sums, even before saturation

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139 and Proposition 5.15(2), p. 140; the scaled five-site products and strict separation from pure products below test the local results, not examples given in the source.
-/

open Module Polynomial Finset Cslib.CodingTheory ReedSolomon ReedSolomon.Products
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev K := ZMod 5
private abbrev W := Fin 5 → K
private def a : W := fun i ↦ i.val
private def v : W := fun i ↦ if i = 0 then 2 else 1
private def w : W := fun i ↦ if i = 0 then 3 else 4
private lemma ha : Function.Injective a := by change ∀ ⦃x y : Fin 5⦄, a x = a y → x = y; decide
private lemma hv : ∀ i, v i ≠ 0 := by decide
private lemma hw : ∀ i, w i ≠ 0 := by decide

-- Products of affine words have dimension three and distance three; quadratics give
-- dimension five, distance one, with the identical sites and the same nonconstant scalings.
example : finrank K (weighted a v 2 * weighted a w 2) = 3 ∧
    LinearCode.minDist (weighted a v 2 * weighted a w 2) = 3 := by
  have h := product_parameters a v w ha hv hw 2 2; exact ⟨h.1, h.2.2⟩
example : weighted a v 3 * weighted a w 3 = ⊤ ∧
    LinearCode.minDist (weighted a v 3 * weighted a w 3) = 1 := by
  have h := product_parameters a v w ha hv hw 3 3; exact ⟨h.2.1.mpr (by decide), h.2.2⟩
example : weighted a v 0 * weighted a w 4 = ⊥ := by
  apply Submodule.finrank_eq_zero.mp; exact (product_parameters a v w ha hv hw 0 4).1

private noncomputable def target := (v * w) * encode a (X ^ 2 + C (2 : K))
private lemma affine (p : K[X]) (hp : p.degree < 2) (i : Fin 5) :
    encode a p i = p.coeff 0 + p.coeff 1 * a i := by
  have deg : p.natDegree < 2 := by
    by_cases e : p = 0
    · simp [e]
    · exact (natDegree_lt_iff_degree_lt e).mpr hp
  simp [encode, eval_eq_sum_range' deg, sum_range_succ]

-- X²+2 does not split over F₅. The scaled target belongs to the product span but is
-- not a pure product: no two affine factors give these five evaluations.
example : target ∈ weighted a v 2 * weighted a w 2 ∧
    ¬∃ x ∈ weighted a v 2, ∃ y ∈ weighted a w 2, x * y = target := by
  constructor
  · rw [product]; apply (membership ..).mpr; refine ⟨X ^ 2 + C 2, ?_, rfl⟩
    apply (degree_add_le ..).trans_lt; apply max_lt
    · norm_num [cutoff, degree_X_pow]
    · exact degree_C_le.trans_lt (by norm_num [cutoff])
  · rintro ⟨x, hx, y, hy, H⟩
    obtain ⟨p, hp, rfl⟩ := (membership ..).mp hx; obtain ⟨q, hq, rfl⟩ := (membership ..).mp hy
    have impossible : ¬∃ b c d e : K, ∀ i, (b + c * a i) * (d + e * a i) = a i ^ 2 + 2 := by decide
    apply impossible; refine ⟨p.coeff 0, p.coeff 1, q.coeff 0, q.coeff 1, fun i ↦ ?_⟩
    have eq := congrFun H i
    simp only [target, Pi.mul_apply, mul_mul_mul_comm, encode, eval_add, eval_pow,
      eval_X, eval_C] at eq
    rw [← affine p hp, ← affine q hq]
    exact mul_left_cancel₀ (mul_ne_zero (hv i) (hw i)) eq

-- Three copies of site zero, one active copy of site one, and a zero multiplier at site
-- two. An affine word may hit either active site or both, but cannot have weight two.
private def sites : W := fun i ↦ if i.val < 3 then 0 else if i.val = 3 then 1 else 2
private def scale : W := fun i ↦ if i.val = 4 then 0 else 1
example : finrank K (weighted sites scale 2) = 2 ∧
    ¬∃ z ∈ weighted sites scale 2, hammingNorm z = 2 := by
  constructor
  · rw [active_rank]; decide
  · exact mt (positive_weights sites scale 2 2 (by decide)).mp (by decide)

-- Starting with a cutoff-two GRS code on these five points, the third product power
-- is still proper; the fourth is already the full space.
example : finrank K ↥(weighted a v 2 ^ 3) = 4 ∧ weighted a v 2 ^ 4 = ⊤ :=
  ⟨(powers a v ha hv 1 2).2.1, (powers a v ha hv 1 3).2.2.mpr (by decide)⟩

-- Factors with different zero supports on repeated sites: `scale` is zero at the last
-- coordinate (site two), `scale'` at the fourth (site one). Each factor has rank two, but
-- the product multiplier is active only on the three copies of site zero, so the product
-- span has rank one, below the combined cutoff three.
private def scale' : W := fun i ↦ if i.val = 3 then 0 else 1
example : finrank K (weighted sites scale 2) = 2 ∧ finrank K (weighted sites scale' 2) = 2 ∧
    finrank K (weighted sites scale 2 * weighted sites scale' 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [active_rank]; decide
  · rw [active_rank]; decide
  · rw [product, active_rank]; decide

-- Strict oversaturation at positive length: cutoff seven on five sites gives the whole
-- space, of dimension five and distance one.
example : weighted a v 4 * weighted a w 4 = ⊤ ∧
    finrank K (weighted a v 4 * weighted a w 4) = 5 ∧
    LinearCode.minDist (weighted a v 4 * weighted a w 4) = 1 := by
  have h := product_parameters a v w ha hv hw 4 4
  exact ⟨h.2.1.mpr (by decide), h.1, h.2.2⟩

-- Empty length: the product is the whole (zero) space, of dimension zero, and its distance
-- is infinity rather than one.
example (a₀ v₀ w₀ : Fin 0 → K) :
    weighted a₀ v₀ 2 * weighted a₀ w₀ 2 = ⊤ ∧
    finrank K (weighted a₀ v₀ 2 * weighted a₀ w₀ 2) = 0 ∧
    LinearCode.minDist (weighted a₀ v₀ 2 * weighted a₀ w₀ 2) = ⊤ := by
  have h := product_parameters a₀ v₀ w₀ (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) 2 2
  exact ⟨h.2.1.mpr (Nat.zero_le _), h.1, h.2.2⟩

-- Unit bridge: with the multipliers of `v` and `w` taken as units, `weighted` is the
-- generalized Reed–Solomon code, `code_parameters` gives its rank and distance, and the
-- product of the two generalized Reed–Solomon codes is the cutoff-three one with
-- multipliers `v * w`.
private def u : Fin 5 → Kˣ := fun i ↦ Units.mk0 (v i) (hv i)
private def u' : Fin 5 → Kˣ := fun i ↦ Units.mk0 (w i) (hw i)
example : weighted a v 2 = GeneralizedReedSolomon.code a 2 u := weighted_units a u 2
example : finrank K (weighted a v 2) = 2 ∧ LinearCode.minDist (weighted a v 2) = 4 := by
  rw [show weighted a v 2 = GeneralizedReedSolomon.code a 2 u from weighted_units a u 2]
  exact GeneralizedReedSolomon.code_parameters ha u (by decide) (by decide)
example : GeneralizedReedSolomon.code a 2 u * GeneralizedReedSolomon.code a 2 u' =
      weighted a (v * w) 3 ∧
    finrank K (GeneralizedReedSolomon.code a 2 u * GeneralizedReedSolomon.code a 2 u') = 3 := by
  rw [generalizedReedSolomon_product, ← weighted_units]
  exact ⟨rfl, (GeneralizedReedSolomon.code_parameters ha (u * u') (by decide) (by decide)).1⟩
