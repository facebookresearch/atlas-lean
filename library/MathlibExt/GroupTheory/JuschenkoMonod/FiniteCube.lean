/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.Algebra.Order.BigOperators.ProdSubProdLeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Product amplitudes on finite Boolean cubes

The inner product of two product vectors factors over the sites. For nonnegative unit
vectors at each site, a bound on the sum of the local correlation deficits controls the
variation between the squares of the two product vectors.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

variable {I : Type*} [DecidableEq I]

/-- Product of local amplitudes indexed by membership bits of `E`, over the finite window `J`. -/
@[expose] noncomputable def cubeAmp (J : Finset I) (u : I → Bool → ℝ) (E : Finset I) : ℝ :=
  ∏ j ∈ J, if j ∈ E then u j true else u j false

/-- Inner products of product vectors on a finite Boolean cube factor into the product
of their two-coordinate local inner products. -/
theorem cube_inner (J : Finset I) (u v : I → Bool → ℝ) :
    (∑ E ∈ J.powerset, cubeAmp J u E * cubeAmp J v E) =
    ∏ i ∈ J, (u i true * v i true + u i false * v i false) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro E hE
  rw [cubeAmp, cubeAmp, ← Finset.prod_mul_distrib]
  have bit (i : I) : (if i ∈ E then u i true else u i false) *
      (if i ∈ E then v i true else v i false) =
      (if i ∈ E then u i true * v i true else u i false * v i false) := by split <;> rfl
  simp_rw [bit]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hE),
    Finset.filter_notMem_eq_sdiff]

/-- Unit local vectors give a unit product vector on a finite Boolean cube. -/
theorem cube_unit (J : Finset I) (u : I → Bool → ℝ) (hu : ∀ i, u i true ^ 2 + u i false ^ 2 = 1) :
    (∑ E ∈ J.powerset, cubeAmp J u E ^ 2) = 1 := by
  simpa only [← sq, hu, Finset.prod_const_one] using cube_inner J u u

omit [DecidableEq I] in
/-- For finitely many numbers between zero and one, the deficit of their product from one
is at most the sum of the individual deficits. -/
theorem prod_deficit (J : Finset I) (f : I → ℝ) (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ 1) :
    1 - ∏ i ∈ J, f i ≤ ∑ i ∈ J, (1 - f i) := by
  simpa only [Finset.prod_const_one] using Finset.prod_sub_prod_le_sum J (fun _ => 1) f
    (fun i _ => lo i) (fun i _ => hi i) (fun _ _ => le_rfl)

/-- For nonnegative unit site vectors and any positive `t`, the `ℓ¹` distance of the squared
product vectors is at most the sum of site correlation deficits divided by `t`, plus `2t`. -/
theorem cube_square_variation (J : Finset I) (u v : I → Bool → ℝ)
    (hu : ∀ i, u i true ^ 2 + u i false ^ 2 = 1) (hv : ∀ i, v i true ^ 2 + v i false ^ 2 = 1)
    (upos : ∀ i b, 0 ≤ u i b) (vpos : ∀ i b, 0 ≤ v i b) {t : ℝ} (ht : 0 < t) :
    (∑ E ∈ J.powerset, |cubeAmp J u E ^ 2 - cubeAmp J v E ^ 2|) ≤
      (∑ i ∈ J, (1 - (u i true * v i true + u i false * v i false))) / t + 2 * t := by
  let c (i : I) := u i true * v i true + u i false * v i false
  have clo (i : I) : 0 ≤ c i :=
    add_nonneg (mul_nonneg (upos ..) (vpos ..)) (mul_nonneg (upos ..) (vpos ..))
  have chi (i : I) : c i ≤ 1 := by
    dsimp [c]
    nlinarith [sq_nonneg (u i true - v i true), sq_nonneg (u i false - v i false), hu i, hv i]
  let a := cubeAmp J u
  let b := cubeAmp J v
  have au := cube_unit J u hu
  have bu := cube_unit J v hv
  have inner : (∑ E ∈ J.powerset, a E * b E) = ∏ i ∈ J, c i := cube_inner J u v
  have deficit := prod_deficit J c clo chi
  have ple : ∏ i ∈ J, c i ≤ 1 := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (s := J)
      (fun i _ => clo i) (fun i _ => chi i)
  have pt (E : Finset I) : 2*t*|a E ^ 2 - b E ^ 2| ≤
      (a E ^ 2 + b E ^ 2 - 2 * (a E * b E)) + t^2 * (a E ^ 2 + b E ^ 2 + 2 * (a E * b E)) := by
    rcases le_total (b E ^ 2) (a E ^ 2) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [sq_nonneg ((a E - b E) - t*(a E + b E))]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [sq_nonneg ((a E - b E) + t*(a E + b E))]
  have h := Finset.sum_le_sum (s := J.powerset) (fun E _ => pt E)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, inner] at h
  change (∑ E ∈ J.powerset, a E ^ 2) = 1 at au
  change (∑ E ∈ J.powerset, b E ^ 2) = 1 at bu
  rw [au, bu] at h
  change (∑ E ∈ J.powerset, |a E ^ 2 - b E ^ 2|) ≤ (∑ i ∈ J, (1 - c i)) / t + 2*t
  apply le_of_mul_le_mul_left (a := 2*t) _ (by positivity)
  rw [mul_add, mul_assoc 2 t (_ / t), mul_div_cancel₀ _ ht.ne']
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ple)]

end MathlibExt.GroupTheory.JuschenkoMonod
