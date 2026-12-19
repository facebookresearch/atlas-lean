/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendPartitions
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesQEulerProductPowPrimePowCongruence

/-!
# Infinite family of congruences modulo three for POND partitions

Sellers' infinite family follows from the base and internal congruences for `pondCount`.
The proof reduces its generating function modulo three, applies the square-theta
three-dissection, and inducts on the family index.

## References

James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

namespace pondCount_infinite_family

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev S := (ZMod 3)⟦X⟧

private noncomputable def f (k : ℕ) : S := map (Int.castRingHom (ZMod 3)) (qEulerProduct k)

private noncomputable def invf (k : ℕ) : S := invOfUnit (f k) 1

private theorem f_invf (k : ℕ) (hk : 0 < k) : f k * invf k = 1 := by
  apply PowerSeries.mul_invOfUnit
  simp only [f, ← coeff_zero_eq_constantCoeff, coeff_map]
  rw [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct hk]
  rfl

private instance : CharP S 3 := charP_of_injective_ringHom C_injective 3

private abbrev K := FractionRing S

private instance : CharP K 3 :=
  charP_of_injective_ringHom (IsFractionRing.injective S K) 3

private noncomputable abbrev ρ : S →+* K := algebraMap S K

private noncomputable abbrev F (k : ℕ) : K := ρ (f k)

private theorem F_ne (k : ℕ) (hk : 0 < k) : F k ≠ 0 := by
  apply IsUnit.ne_zero
  apply IsUnit.map ρ
  apply isUnit_iff_constantCoeff.mpr
  have h : constantCoeff (f k) = 1 := by
    simp only [f, ← coeff_zero_eq_constantCoeff, coeff_map]
    rw [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct hk]
    rfl
  rw [h]
  exact isUnit_one

private theorem rho_invf (k : ℕ) (hk : 0 < k) : ρ (invf k) = (F k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  simpa only [map_mul, map_one, F] using congrArg ρ (f_invf k hk)

private noncomputable abbrev E : S →ₐ[ZMod 3] S := expand 3 (by decide)

private theorem expand_f (d k : ℕ) (hd : d ≠ 0) (hk : 0 < k) :
    expand d hd (f k) = f (d * k) := by
  simp only [f, qEulerProduct_eq_expand k hk.ne',
    qEulerProduct_eq_expand (d * k) (Nat.mul_ne_zero hd hk.ne')]
  rw [map_expand, ← expand_mul, map_expand]

private theorem expandf (k : ℕ) (hk : 0 < k) : E (f k) = f (3 * k) :=
  expand_f 3 k (by decide) hk

private theorem f_cube (k : ℕ) (hk : 0 < k) : f k ^ 3 = f (3 * k) := by
  ext n
  simp only [f, ← map_pow, coeff_map]
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mpr
  have h := qEulerProduct_pow_prime_pow_congruence 3 1 1 k (by decide)
    (by decide) (by decide) hk n
  simpa only [pow_one, mul_one, Nat.sub_self, pow_zero] using Int.modEq_iff_dvd.mp h

private theorem theta_dissection :
    F 1 ^ 2 * F 6 * F 9 * F 18 =
      F 2 * F 6 * F 9 ^ 3 - 2 * ρ X * F 2 * F 3 * F 18 ^ 3 := by
  have h := congrArg (fun g : ℤ⟦X⟧ => ρ (map (Int.castRingHom (ZMod 3)) g))
    qEulerProduct_sq_div_three_dissection
  simpa only [map_mul, map_pow, map_sub, map_ofNat, map_X, F, f] using h

private theorem F_cube (k : ℕ) (hk : 0 < k) : F k ^ 3 = F (3 * k) := by
  simpa only [map_pow, F] using congrArg ρ (f_cube k hk)

private theorem theta_fraction : F 1 ^ 2 / F 2 =
    F 9 ^ 2 / F 18 - 2 * ρ X * F 3 * F 18 ^ 2 / (F 6 * F 9) := by
  field_simp [F_ne 2 (by decide), F_ne 6 (by decide), F_ne 9 (by decide),
    F_ne 18 (by decide)]
  linear_combination theta_dissection

private theorem psi_dissection :
    f 2 ^ 2 * invf 1 = f 6 * f 9 ^ 2 * invf 3 * invf 18 + X * f 18 ^ 2 * invf 9 := by
  apply IsFractionRing.injective S K
  simp only [map_add, map_mul, map_pow, rho_invf 1 (by decide),
    rho_invf 3 (by decide), rho_invf 18 (by decide), rho_invf 9 (by decide), F]
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  calc
    F 2 ^ 2 * (F 1)⁻¹ = (F 6 / F 3) * (F 1 ^ 2 / F 2) := by
      rw [← F_cube 1 (by decide), ← F_cube 2 (by decide)]
      field_simp
    _ = (F 6 / F 3) *
        (F 9 ^ 2 / F 18 - 2 * ρ X * F 3 * F 18 ^ 2 / (F 6 * F 9)) := by
      rw [theta_fraction]
    _ = F 6 * F 9 ^ 2 * (F 3)⁻¹ * (F 18)⁻¹ + ρ X * F 18 ^ 2 * (F 9)⁻¹ := by
      field_simp [F_ne 3 (by decide), F_ne 6 (by decide), F_ne 9 (by decide),
        F_ne 18 (by decide)]
      linear_combination -(ρ X * F 18 ^ 3 * F 3) * h3

private noncomputable def P : S := mk fun n => (pondCount n : ZMod 3)

private def weight (i c : ℕ) : ZMod 3 := if Odd i → c ≠ 1 then 1 else 0

private theorem weight_genFun : Nat.Partition.genFun weight = P := by
  ext n
  simp_rw [Nat.Partition.coeff_genFun, Finsupp.prod, weight, Finset.prod_boole]
  simp [P, pondCount, IsPondParts]

private theorem generating_reduction : f 3 * f 4 ^ 2 * P = f 2 ^ 4 := by
  have he (k : ℕ) (hk : 0 < k) :
      HasProd (fun i : ℕ => (1 : S) - X ^ (k * (i + 1))) (f k) := by
    have hone : HasProd (fun i : ℕ => (1 : S) - X ^ (i + 1)) (f 1) := by
      convert WithPiTopology.hasProd_one_sub_X_pow (ZMod 3) using 1
      ext n
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨j, rfl⟩ := hn
        simp [f, qEulerProduct_one, coeff_map, coeff_pentagonalSeries_pentagonal]
      · simp [f, qEulerProduct_one, coeff_map, coeff_pentagonalSeries_eq_zero _ hn]
    have hcont : Continuous (expand k hk.ne' : S → S) := by
      rw [continuous_iff_continuousAt]
      intro A
      rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
      intro n
      by_cases hd : k ∣ n
      · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff (ZMod 3) (n / k)).tendsto A
      · simp [coeff_expand, hd]
    have hf : expand k hk.ne' (f 1) = f k := by
      simp only [f, qEulerProduct_one, qEulerProduct_eq_expand k hk.ne', map_expand]
    simpa only [Function.comp_def, map_sub, map_one, map_pow, expand_X, ← pow_mul, hf] using
      hone.map (expand k hk.ne') hcont
  have heven (k : ℕ) (hk : 0 < k) :
      HasProd (fun i : ℕ => if Even (i + 1) then 1 - ((X : S) ^ (i + 1)) ^ k else 1)
        (f (2 * k)) := by
    rw [← one_mul (f (2 * k))]
    apply HasProd.even_mul_odd
    · apply hasProd_one.congr_fun
      intro i
      simp [parity_simps]
    · apply (he (2 * k) (by omega)).congr_fun
      intro i
      rw [ite_eq_left (show Even (2 * i + 1 + 1) from ⟨i + 1, by omega⟩), ← pow_mul]
      ring_nf
  have hcor : HasProd (fun i : ℕ => if Odd (i + 1) then
      1 - (X : S) ^ (i + 1) + (X ^ (i + 1)) ^ 2 else 1) (f 1 * P) := by
    rw [← weight_genFun]
    have heuler := he 1 (by decide)
    simp only [one_mul] at heuler
    apply (heuler.mul (Nat.Partition.hasProd_genFun weight)).congr_fun
    intro i
    let y : S := X ^ (i + 1)
    let omitted := if Odd (i + 1) then y else 0
    have hy : y.constantCoeff = 0 := by simp [y]
    have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy
    have h := hs.hasSum.sub (hasSum_ite_eq (1 : ℕ) omitted)
    have hfactor : 1 + ∑' j : ℕ, weight (i + 1) (j + 1) • y ^ (j + 1) =
        (∑' j : ℕ, y ^ j) - omitted := by
      rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
      simp only [pow_zero, Nat.zero_ne_one, ite_false, sub_zero]
      congr 1
      apply tsum_congr
      intro j
      by_cases ho : Odd (i + 1) <;> cases j <;> simp [weight, omitted, ho]
    simp only [pow_mul]
    change (if Odd (i + 1) then 1 - y + y ^ 2 else 1) =
      (1 - y) * (1 + ∑' j : ℕ, weight (i + 1) (j + 1) • y ^ (j + 1))
    rw [hfactor, mul_sub, mul_comm (1 - y) (∑' j : ℕ, y ^ j),
      WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy]
    by_cases ho : Odd (i + 1) <;> simp [omitted, ho]
    ring
  let a (i : ℕ) : S := if Odd (i + 1) then X ^ (i + 1) else 0
  have hm : Multipliable (fun i : ℕ => 1 + a i) := by
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n, ?_⟩
    intro i hi
    dsimp [a]
    split_ifs
    · rw [order_X_pow]
      norm_cast
      omega
    · simp
  let H := ∏' i : ℕ, (1 + a i)
  have hH : H * f 1 * f 4 = f 2 ^ 2 := by
    have lhs := (hm.hasProd.mul (he 1 (by decide))).mul (heven 2 (by decide))
    have rhs := (he 2 (by decide)).mul (heven 1 (by decide))
    simp only [one_mul] at lhs rhs
    rw [pow_two]
    apply HasProd.unique lhs
    apply rhs.congr_fun
    intro i
    by_cases hv : Even (i + 1)
    · have ho : ¬ Odd (i + 1) := Nat.not_odd_iff_even.mpr hv
      simp only [a, ho, hv, ite_false, ite_true, add_zero, pow_one, one_mul, pow_mul]
      ring
    · have ho : Odd (i + 1) := Nat.not_even_iff_odd.mp hv
      simp only [a, ho, hv, ite_true, ite_false, pow_mul, mul_one]
      ring
  have hP : f 1 * P = H ^ 2 := by
    apply HasProd.unique hcor
    apply hm.hasProd.pow 2 |>.congr_fun
    intro i
    by_cases ho : Odd (i + 1) <;> simp [a, ho]
    have h3 : (3 : S) = 0 := CharP.cast_eq_zero S 3
    linear_combination -(X ^ (i + 1)) * h3
  calc
    f 3 * f 4 ^ 2 * P = f 1 ^ 3 * f 4 ^ 2 * P := by rw [f_cube 1 (by decide)]
    _ = (f 1 * P) * f 1 ^ 2 * f 4 ^ 2 := by ring
    _ = H ^ 2 * f 1 ^ 2 * f 4 ^ 2 := by rw [hP]
    _ = (H * f 1 * f 4) ^ 2 := by ring
    _ = f 2 ^ 4 := by rw [hH]; ring

private theorem expand_inv (d k : ℕ) (hd : d ≠ 0) (hk : 0 < k) :
    expand d hd (invf k) = invf (d * k) := by
  have hleft : expand d hd (invf k) * f (d * k) = 1 := by
    rw [← expand_f d k hd hk, ← map_mul, mul_comm, f_invf k hk, map_one]
  exact left_inv_eq_right_inv hleft (f_invf (d * k) (Nat.mul_pos (Nat.pos_of_ne_zero hd) hk))

private theorem expand_invf (k : ℕ) (hk : 0 < k) : E (invf k) = invf (3 * k) :=
  expand_inv 3 k (by decide) hk

private noncomputable def slice (r : ℕ) : S →ₗ[ZMod 3] S where
  toFun A := mk fun n => coeff (3 * n + r) A
  map_add' A B := by ext n; simp
  map_smul' c A := by ext n; simp

private theorem slice_shift (r : ℕ) (A : S) : slice r (X ^ r * E A) = A := by
  ext n
  simp only [slice, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]
  rw [mul_comm (X ^ r) (E A), coeff_mul_X_pow, coeff_expand_mul]

private theorem slice_shift_zero (r s : ℕ) (hr : r < 3) (hs : s % 3 ≠ r) (A : S) :
    slice r (X ^ s * E A) = 0 := by
  ext n
  simp only [slice, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, map_zero]
  rw [mul_comm (X ^ s) (E A), coeff_mul_X_pow']
  split_ifs with h
  · apply coeff_expand_of_not_dvd
    intro hd
    obtain ⟨k, hk⟩ := hd
    omega
  · rfl

private theorem slice_expand_zero (r : ℕ) (hr : r < 3) (h0 : r ≠ 0) (A : S) :
    slice r (E A) = 0 := by
  simpa only [pow_zero, one_mul] using slice_shift_zero r 0 hr (by omega) A

private theorem theta_series : f 1 ^ 2 * invf 2 =
    f 9 ^ 2 * invf 18 - 2 * X * f 3 * f 18 ^ 2 * invf 6 * invf 9 := by
  apply IsFractionRing.injective S K
  simpa only [map_mul, map_pow, map_sub, map_ofNat, rho_invf 2 (by decide),
    rho_invf 18 (by decide), rho_invf 6 (by decide), rho_invf 9 (by decide), F,
    div_eq_mul_inv, mul_inv, mul_assoc] using theta_fraction

private theorem theta_two : f 2 ^ 2 * invf 4 =
    f 18 ^ 2 * invf 36 - 2 * X ^ 2 * f 6 * f 36 ^ 2 * invf 12 * invf 18 := by
  have h := congrArg (expand 2 (by decide)) theta_series
  simpa only [map_mul, map_pow, map_sub, map_ofNat, expand_X,
    expand_f 2 1 (by decide) (by decide), expand_f 2 9 (by decide) (by decide),
    expand_f 2 3 (by decide) (by decide), expand_f 2 18 (by decide) (by decide),
    expand_inv 2 2 (by decide) (by decide), expand_inv 2 18 (by decide) (by decide),
    expand_inv 2 6 (by decide) (by decide), expand_inv 2 9 (by decide) (by decide)] using h

private theorem P_theta : P = (f 2 ^ 2 * invf 4) ^ 2 * invf 3 := by
  apply IsFractionRing.injective S K
  have h := congrArg ρ generating_reduction
  simp only [map_mul, map_pow] at h ⊢
  rw [rho_invf 4 (by decide), rho_invf 3 (by decide)]
  field_simp [F_ne 4 (by decide), F_ne 3 (by decide)]
  linear_combination h

private noncomputable def G : S := 2 * f 2 * f 6 * f 12 * invf 1 * invf 4

private theorem P_dissection :
    P = E ((f 6 ^ 2 * invf 12) ^ 2 * invf 1) +
      X ^ 2 * E (-4 * (f 6 ^ 2 * invf 12) *
        (f 2 * f 12 ^ 2 * invf 4 * invf 6) * invf 1) +
      X ^ 4 * E (4 * (f 2 * f 12 ^ 2 * invf 4 * invf 6) ^ 2 * invf 1) := by
  rw [P_theta, theta_two]
  simp only [map_mul, map_pow, map_neg, map_ofNat,
    expandf 6 (by decide), expandf 2 (by decide), expandf 12 (by decide),
    expand_invf 12 (by decide), expand_invf 1 (by decide),
    expand_invf 4 (by decide), expand_invf 6 (by decide)]
  ring

private theorem slice_P : slice 2 P = G := by
  rw [P_dissection, map_add, map_add, slice_expand_zero 2 (by decide) (by decide),
    slice_shift, slice_shift_zero 2 4 (by decide) (by decide), zero_add, add_zero]
  have hm4 : (-4 : S) = 2 := by
    linear_combination -(2 : S) * (CharP.cast_eq_zero S 3)
  rw [hm4]
  apply IsFractionRing.injective S K
  simp only [G, map_mul, map_pow, map_ofNat, F, rho_invf 12 (by decide),
    rho_invf 4 (by decide), rho_invf 6 (by decide), rho_invf 1 (by decide)]
  field_simp [F_ne 12 (by decide), F_ne 4 (by decide), F_ne 6 (by decide), F_ne 1 (by decide)]

private theorem G_psi : G = 2 * E (f 2) * (f 2 ^ 2 * invf 1) * (f 4 ^ 2 * invf 2) := by
  apply IsFractionRing.injective S K
  simp only [G, map_mul, map_pow, map_ofNat, expandf 2 (by decide), F,
    rho_invf 1 (by decide), rho_invf 4 (by decide), rho_invf 2 (by decide)]
  have h4 := F_cube 4 (by decide)
  norm_num only at h4
  simp only [F, ρ] at h4 ⊢
  rw [← h4]
  field_simp [F_ne 1 (by decide), F_ne 4 (by decide), F_ne 2 (by decide)]

private theorem psi_two : f 4 ^ 2 * invf 2 =
    f 12 * f 18 ^ 2 * invf 6 * invf 36 + X ^ 2 * f 36 ^ 2 * invf 18 := by
  have h := congrArg (expand 2 (by decide)) psi_dissection
  simpa only [map_add, map_mul, map_pow, expand_X,
    expand_f 2 2 (by decide) (by decide), expand_f 2 6 (by decide) (by decide),
    expand_f 2 9 (by decide) (by decide), expand_f 2 18 (by decide) (by decide),
    expand_inv 2 1 (by decide) (by decide), expand_inv 2 3 (by decide) (by decide),
    expand_inv 2 18 (by decide) (by decide), expand_inv 2 9 (by decide) (by decide)] using h

private theorem G_dissection :
    G = E (2 * f 2 * (f 2 * f 3 ^ 2 * invf 1 * invf 6) *
        (f 4 * f 6 ^ 2 * invf 2 * invf 12)) +
      X * E (2 * f 2 * (f 6 ^ 2 * invf 3) *
        (f 4 * f 6 ^ 2 * invf 2 * invf 12)) +
      X ^ 2 * E (2 * f 2 * (f 2 * f 3 ^ 2 * invf 1 * invf 6) *
        (f 12 ^ 2 * invf 6)) +
      X ^ 3 * E (2 * f 2 * (f 6 ^ 2 * invf 3) * (f 12 ^ 2 * invf 6)) := by
  rw [G_psi, psi_dissection, psi_two]
  simp only [map_mul, map_pow, map_ofNat, expandf 2 (by decide), expandf 3 (by decide),
    expandf 4 (by decide), expandf 6 (by decide), expandf 12 (by decide),
    expand_invf 1 (by decide), expand_invf 2 (by decide), expand_invf 3 (by decide),
    expand_invf 6 (by decide), expand_invf 12 (by decide)]
  ring

private noncomputable def H : S := 2 * f 2 ^ 2 * f 3 ^ 2 * f 12 ^ 2 * invf 1 * invf 6 ^ 2

private theorem slice_G : slice 2 G = H := by
  rw [G_dissection, map_add, map_add, map_add,
    slice_expand_zero 2 (by decide) (by decide)]
  have hs1 (A : S) : slice 2 (X * E A) = 0 := by
    simpa only [pow_one] using slice_shift_zero 2 1 (by decide) (by decide) A
  rw [hs1, slice_shift, slice_shift_zero 2 3 (by decide) (by decide), zero_add, zero_add, add_zero]
  simp only [H]
  ring

private theorem H_theta : H = 2 * E (f 1 * f 4 ^ 2 * invf 2) * (f 1 ^ 2 * invf 2) := by
  apply IsFractionRing.injective S K
  simp only [H, map_mul, map_pow, map_ofNat, expandf 1 (by decide),
    expandf 4 (by decide), expand_invf 2 (by decide), F,
    rho_invf 1 (by decide), rho_invf 6 (by decide), rho_invf 2 (by decide)]
  have h1 := F_cube 1 (by decide)
  have h2 := F_cube 2 (by decide)
  have h4 := F_cube 4 (by decide)
  norm_num only at h1 h2 h4
  simp only [F, ρ] at h1 h2 h4 ⊢
  rw [← h1, ← h2, ← h4]
  field_simp [F_ne 1 (by decide), F_ne 2 (by decide)]

private theorem H_dissection :
    H = E (2 * (f 1 * f 4 ^ 2 * invf 2) * (f 3 ^ 2 * invf 6)) +
      X * E (-4 * (f 1 * f 4 ^ 2 * invf 2) *
        (f 1 * f 6 ^ 2 * invf 2 * invf 3)) := by
  rw [H_theta, theta_series]
  simp only [map_mul, map_pow, map_neg, map_ofNat, expandf 1 (by decide),
    expandf 3 (by decide), expandf 4 (by decide), expandf 6 (by decide),
    expand_invf 2 (by decide), expand_invf 3 (by decide), expand_invf 6 (by decide)]
  ring

private theorem slice_H_zero : slice 2 H = 0 := by
  have hs1 (A : S) : slice 2 (X * E A) = 0 := by
    simpa only [pow_one] using slice_shift_zero 2 1 (by decide) (by decide) A
  rw [H_dissection, map_add, slice_expand_zero 2 (by decide) (by decide), hs1, zero_add]

private theorem slice_H_one : slice 1 H = G := by
  have hs1 (A : S) : slice 1 (X * E A) = A := by simpa only [pow_one] using slice_shift 1 A
  rw [H_dissection, map_add, slice_expand_zero 1 (by decide) (by decide), hs1, zero_add]
  have hm4 : (-4 : S) = 2 := by
    linear_combination -(2 : S) * (CharP.cast_eq_zero S 3)
  rw [hm4]
  apply IsFractionRing.injective S K
  simp only [G, map_mul, map_pow, map_ofNat, F, rho_invf 2 (by decide),
    rho_invf 3 (by decide), rho_invf 1 (by decide), rho_invf 4 (by decide)]
  have h1 := F_cube 1 (by decide)
  have h2 := F_cube 2 (by decide)
  have h4 := F_cube 4 (by decide)
  norm_num only at h1 h2 h4
  simp only [F, ρ] at h1 h2 h4 ⊢
  rw [← h1, ← h2, ← h4]
  field_simp [F_ne 1 (by decide), F_ne 2 (by decide), F_ne 4 (by decide)]

private theorem base_congruence (n : ℕ) : pondCount (27 * n + 26) ≡ 0 [MOD 3] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h := congrArg (coeff n) slice_H_zero
  rw [← slice_G, ← slice_P] at h
  simp only [slice, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, P, map_zero] at h
  convert h using 1
  congr 2
  ring

private theorem internal_congruence (n : ℕ) :
    pondCount (27 * n + 17) ≡ pondCount (3 * n + 2) [MOD 3] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have h := congrArg (coeff n) slice_H_one
  rw [← slice_G, ← slice_P] at h
  simp only [slice, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, P] at h
  convert h using 1
  congr 2
  ring

private theorem family_from_congruences
    (hbase : ∀ n : ℕ, pondCount (27 * n + 26) ≡ 0 [MOD 3])
    (hstep : ∀ n : ℕ, pondCount (27 * n + 17) ≡ pondCount (3 * n + 2) [MOD 3])
    (α n : ℕ) (hα : 1 ≤ α) :
    pondCount (3 ^ (2 * α + 1) * n + (23 * 3 ^ (2 * α) + 1) / 8) ≡ 0 [MOD 3] := by
  have hden (a : ℕ) :
      8 * ((23 * 3 ^ (2 * a) + 1) / 8) = 23 * 3 ^ (2 * a) + 1 := by
    have hmod : 3 ^ (2 * a) % 8 = 1 := by
      have h := (show Nat.ModEq 8 9 1 by decide).pow a
      simpa only [Nat.ModEq, one_pow, pow_mul, show 3 ^ 2 = 9 by decide,
        show 1 % 8 = 1 by decide] using h
    omega
  induction α, hα using Nat.le_induction with
  | base => simpa using hbase n
  | succ a ha ih =>
    let j := 3 ^ (2 * a + 1) * n + (23 * 3 ^ (2 * a) + 1) / 8
    have hj : j % 3 = 2 := by
      have hp : 3 ^ (2 * a) % 3 = 0 := by
        obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        rw [hb, show 2 * (b + 1) = 2 * b + 1 + 1 by omega, pow_succ]
        omega
      have hpow : 3 ^ (2 * a + 1) = 3 * 3 ^ (2 * a) := by rw [pow_succ]; omega
      have hd := hden a
      dsimp [j]
      rw [hpow, mul_assoc]
      omega
    have hrec : 3 ^ (2 * (a + 1) + 1) * n +
        (23 * 3 ^ (2 * (a + 1)) + 1) / 8 = 27 * (j / 3) + 17 := by
      have hp : 3 ^ (2 * (a + 1)) = 9 * 3 ^ (2 * a) := by
        rw [show 2 * (a + 1) = 2 * a + 2 by omega, pow_add]
        ring
      have hq : 3 ^ (2 * (a + 1) + 1) = 9 * 3 ^ (2 * a + 1) := by
        rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 2 by omega, pow_add]
        ring
      have hd := hden a
      have he := hden (a + 1)
      rw [hp, show 23 * (9 * 3 ^ (2 * a)) = 207 * 3 ^ (2 * a) by ring] at he
      rw [hq, mul_assoc]
      dsimp [j] at hj ⊢
      omega
    rw [hrec]
    have h := hstep (j / 3)
    have he : 3 * (j / 3) + 2 = j := by omega
    rw [he] at h
    exact h.trans ih

end pondCount_infinite_family

@[expose] public section

/-- **Internal congruence modulo 3 for POND partitions.** Let $\mathrm{pond}(m)$ be the number
of POND partitions of $m$. For every natural number $n$,
$\mathrm{pond}(27n + 17) \equiv \mathrm{pond}(3n + 2) \pmod{3}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 3 (`jis-2024-24.4.7-thm-3`). -/
public theorem pondCount_internal_congruence (n : ℕ) :
    pondCount (27 * n + 17) ≡ pondCount (3 * n + 2) [MOD 3] :=
  pondCount_infinite_family.internal_congruence n

/-- **Infinite family of congruences modulo 3 for POND partitions.** Let $\mathrm{pond}(m)$ be
the number of POND partitions of $m$. For all natural numbers $\alpha \ge 1$ and $n$,
$\mathrm{pond}\left(3^{2\alpha+1} n + (23 \cdot 3^{2\alpha} + 1)/8\right) \equiv 0 \pmod{3}$.

The division by $8$ is exact, since $3^{2\alpha} \equiv 1 \pmod{8}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 5 (`jis-2024-24.4.7-thm-5`). -/
public theorem pondCount_infinite_family (α n : ℕ) (hα : 1 ≤ α) :
    pondCount (3 ^ (2 * α + 1) * n + (23 * 3 ^ (2 * α) + 1) / 8) ≡ 0 [MOD 3] := by
  exact pondCount_infinite_family.family_from_congruences
    pondCount_infinite_family.base_congruence pondCount_infinite_family.internal_congruence α n hα

end

end MetaMathlibExt
