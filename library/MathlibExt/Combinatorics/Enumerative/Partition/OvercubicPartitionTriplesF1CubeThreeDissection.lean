/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionCube
import MathlibExt.NumberTheory.ModularForms.QParamProduct

/-!
# The three-dissection of the cube of Euler's product

The complex q-Pochhammer three-dissection transfers to integer formal power series
by evaluating finite Euler-product monomials and using uniqueness of q-expansion coefficients.

## References

* S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility Properties for
  Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Lemma 2, eq. (41).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

private lemma euler_monomial_hasSum (c : ℤ) (s : ℕ) (ks : List ℕ)
    (hk : ∀ k ∈ ks, k ≠ 0) (τ : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦
      ((coeff n (C c * X ^ s * (ks.map qEulerProduct).prod) : ℤ) : ℂ) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      ((c : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ s *
        (ks.map fun k ↦ eulerFunction (Function.Periodic.qParam 1 (τ : ℂ) ^ k)).prod) := by
  induction ks generalizing τ with
  | nil =>
    simpa +contextual [coeff_C_mul, coeff_X_pow, apply_ite, ite_mul] using
      hasSum_ite_eq s ((c : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ s)
  | cons k ks ih =>
    have hkn : k ≠ 0 := hk k (by simp)
    have hks : ∀ j ∈ ks, j ≠ 0 := fun j hj ↦ hk j (by simp [hj])
    have he (z : UpperHalfPlane) :
        HasSum (fun n : ℕ ↦ ((coeff n (qEulerProduct k) : ℤ) : ℂ) *
          Function.Periodic.qParam 1 (z : ℂ) ^ n)
          (eulerFunction (Function.Periodic.qParam 1 (z : ℂ) ^ k)) := by
      let q := Function.Periodic.qParam 1 (z : ℂ)
      have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
      have hqk : ‖q ^ k‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq hkn
      rw [qEulerProduct_eq_expand k hkn]
      have hinj : Function.Injective (fun m : ℤ ↦ k * pentagonal m) :=
        (mul_right_injective₀ hkn).comp pentagonal_injective
      apply (hinj.hasSum_iff ?_).mp
      · simpa [Function.comp_def, coeff_expand_mul, coeff_pentagonalSeries_pentagonal,
          Int.coe_negOnePow, pow_mul] using hasSum_eulerFunction_pentagonal hqk
      · intro n hn
        by_cases hd : k ∣ n
        · obtain ⟨m, rfl⟩ := hd
          rw [coeff_expand_mul]
          have hp : m ∉ Set.range pentagonal := by
            rintro ⟨j, hj⟩
            exact hn ⟨j, by simp [hj]⟩
          simp [coeff_pentagonalSeries_eq_zero _ hp]
        · simp [coeff_expand_of_not_dvd _ _ _ hd]
    let ι := Int.castRingHom ℂ
    have hm := ModularCurve.hasSum_qParam_mul 1 one_pos
      (map ι (qEulerProduct k)) (map ι (C c * X ^ s * (ks.map qEulerProduct).prod))
      (fun z ↦ eulerFunction (Function.Periodic.qParam 1 (z : ℂ) ^ k))
      (fun z ↦ (c : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ s *
        (ks.map fun j ↦ eulerFunction (Function.Periodic.qParam 1 (z : ℂ) ^ j)).prod)
      (fun z ↦ by simpa only [coeff_map, ι, Int.coe_castRingHom] using he z)
      (fun z ↦ by simpa only [coeff_map, ι, Int.coe_castRingHom] using ih hks z) τ
    simp only [← map_mul, coeff_map] at hm
    simp only [ι, Int.coe_castRingHom] at hm
    have hprod : C c * X ^ s * ((k :: ks).map qEulerProduct).prod =
        qEulerProduct k * (C c * X ^ s * (ks.map qEulerProduct).prod) := by
      simp only [List.map_cons, List.prod_cons]
      ring
    rw [hprod]
    convert hm using 1
    simp only [List.map_cons, List.prod_cons]
    ring

private lemma analytic_cube_cleared (q : ℂ) (hq : ‖q‖ < 1) :
    let f (k : ℕ) := eulerFunction (q ^ k)
    f 1 ^ 3 * f 3 * f 6 ^ 2 * f 9 ^ 3 * f 18 ^ 3 =
      f 6 ^ 3 * f 9 ^ 9 + 4 * q ^ 3 * f 3 ^ 3 * f 18 ^ 9 -
        3 * q * f 3 * f 6 ^ 2 * f 9 ^ 6 * f 18 ^ 3 := by
  intro f
  have hqk (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := by
    dsimp [f]
    rw [eulerFunction_eq_tprod (hqk k hk)]
    simp_rw [sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable
    · intro n he
      have hp : (q ^ k) ^ (n + 1) = 1 := by linear_combination -he
      have ht := pow_lt_one₀ (norm_nonneg (q ^ k)) (hqk k hk) (Nat.succ_ne_zero n)
      simp [← norm_pow, hp] at ht
    · simpa [pow_succ, norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg (q ^ k)) (hqk k hk)).mul_right ‖q ^ k‖
  have hid := qPochhammer_three_dissection_cube q hq
  simp only [QPochhammer.qPochhammerInfRaw_eq_eulerFunction hq,
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hqk 3 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hqk 6 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hqk 9 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hqk 18 (by decide))] at hid
  have hid' : f 1 ^ 3 = f 6 * f 9 ^ 6 / (f 3 * f 18 ^ 3) +
      4 * q ^ 3 * f 3 ^ 2 * f 18 ^ 6 / (f 6 ^ 2 * f 9 ^ 3) - 3 * q * f 9 ^ 3 := by
    simpa only [f, pow_one] using hid
  field_simp [hn 3 (by decide), hn 6 (by decide), hn 9 (by decide),
    hn 18 (by decide)] at hid'
  linear_combination hid'

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **The 3-dissection of $f_1^3$.** For $k \ge 1$ let $f_k = \prod_{m \ge 1} (1 - q^{km})$, an
integer power series in $q$. Then
$$
f_1^3 f_3 f_6^2 f_9^3 f_{18}^3 = f_6^3 f_9^9 + 4 q^3 f_3^3 f_{18}^9 - 3 q f_3 f_6^2 f_9^6 f_{18}^3.
$$
Dividing by $f_3 f_6^2 f_9^3 f_{18}^3$ gives
$f_1^3 = \frac{f_6 f_9^6}{f_3 f_{18}^3} + 4q^3 \frac{f_3^2 f_{18}^6}{f_6^2 f_9^3} - 3q f_9^3$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Lemma 2, eq. (41)
(merged into the record `integers-2024-A80-lem-1`). -/
public theorem f1_cube_three_dissection :
    𝔣 1 ^ 3 * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3 =
      𝔣 6 ^ 3 * 𝔣 9 ^ 9 + 4 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9
        - 3 * X * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 3
    := by
  let L : ℤ⟦X⟧ := 𝔣 1 ^ 3 * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3
  let R : ℤ⟦X⟧ := 𝔣 6 ^ 3 * 𝔣 9 ^ 9 + 4 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9 -
    3 * X * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 3
  have hs (τ : UpperHalfPlane) :
      HasSum (fun n : ℕ ↦ ((coeff n (L - R) : ℤ) : ℂ) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n) 0 := by
    let q := Function.Periodic.qParam 1 (τ : ℂ)
    let f (k : ℕ) := eulerFunction (q ^ k)
    have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hc := analytic_cube_cleared q hq
    change f 1 ^ 3 * f 3 * f 6 ^ 2 * f 9 ^ 3 * f 18 ^ 3 =
      f 6 ^ 3 * f 9 ^ 9 + 4 * q ^ 3 * f 3 ^ 3 * f 18 ^ 9 -
        3 * q * f 3 * f 6 ^ 2 * f 9 ^ 6 * f 18 ^ 3 at hc
    have hL : HasSum (fun n : ℕ ↦ ((coeff n (L) : ℤ) : ℂ) * q ^ n)
        (f 1 ^ 3 * f 3 * f 6 ^ 2 * f 9 ^ 3 * f 18 ^ 3) := by
      have h := euler_monomial_hasSum 1 0 [1, 1, 1, 3, 6, 6, 9, 9, 9, 18, 18, 18] (by simp) τ
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h
      convert h using 1
      · funext n
        dsimp [L]
        congr 3
        simp only [map_one, pow_zero, one_mul, mul_one]
        ring
      · dsimp [f, q]
        simp only [pow_zero, pow_one, Int.cast_one, one_mul, mul_one]
        ring
    have hA : HasSum (fun n : ℕ ↦ ((coeff n (𝔣 6 ^ 3 * 𝔣 9 ^ 9) : ℤ) : ℂ) * q ^ n)
        (f 6 ^ 3 * f 9 ^ 9) := by
      have h := euler_monomial_hasSum 1 0 [6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9] (by simp) τ
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h
      convert h using 1
      · funext n
        congr 3
        simp only [map_one, pow_zero, one_mul, mul_one]
        ring
      · dsimp [f, q]
        simp only [pow_zero, Int.cast_one, one_mul, mul_one]
        ring
    have hB : HasSum (fun n : ℕ ↦ ((coeff n (4 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9) : ℤ) : ℂ) * q ^ n)
        (4 * q ^ 3 * f 3 ^ 3 * f 18 ^ 9) := by
      have h := euler_monomial_hasSum 4 3 [3, 3, 3, 18, 18, 18, 18, 18, 18, 18, 18, 18] (by simp) τ
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h
      convert h using 1
      · funext n
        congr 3
        simp only [map_ofNat, mul_one]
        ring
      · dsimp [f, q]
        simp only [Int.cast_ofNat, mul_one]
        ring
    have hC : HasSum
        (fun n : ℕ ↦ ((coeff n (3 * X * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 3) : ℤ) : ℂ) * q ^ n)
        (3 * q * f 3 * f 6 ^ 2 * f 9 ^ 6 * f 18 ^ 3) := by
      have h := euler_monomial_hasSum 3 1 [3, 6, 6, 9, 9, 9, 9, 9, 9, 18, 18, 18] (by simp) τ
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h
      convert h using 1
      · funext n
        congr 3
        simp only [map_ofNat, pow_one, mul_one]
        ring
      · dsimp [f, q]
        simp only [pow_one, Int.cast_ofNat, mul_one]
        ring
    simpa only [R, map_sub, map_add, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      q, hc, sub_self] using hL.sub ((hA.add hB).sub hC)
  have hcz : UpperHalfPlane.cuspFunction 1 (0 : C(UpperHalfPlane, ℂ)) = 0 := by
    simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (0 : C(UpperHalfPlane, ℂ))) 0 := by
    rw [hcz]
    simpa only [Pi.zero_def] using
      (analyticAt_const (𝕜 := ℂ) (v := (0 : ℂ)) (x := (0 : ℂ)))
  apply PowerSeries.ext
  intro n
  have hz := UpperHalfPlane.qExpansion_coeff_unique (0 : C(UpperHalfPlane, ℂ)) one_pos han
    (by simpa [smul_eq_mul] using hs) n
  have hz' : ((coeff n (L - R) : ℤ) : ℂ) = 0 := by
    simpa only [ContinuousMap.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero,
      map_sub, Int.cast_sub] using hz
  have hzero : coeff n (L - R) = 0 := Int.cast_injective (by simpa only [Int.cast_zero] using hz')
  simpa [L, R, map_sub, sub_eq_zero] using hzero

end

end MetaMathlibExt
