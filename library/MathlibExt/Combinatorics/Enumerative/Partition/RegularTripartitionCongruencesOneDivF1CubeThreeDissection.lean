/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.NumberTheory.ModularForms.QParamProduct


/-!
# The 3-dissection of the reciprocal Euler-product cube

The two denominator-cleared identities for the reciprocal cube of the Euler product.
The first follows from Jacobi's cube series and a product over cube-root rescalings.
The second combines the three-dissections of Ramanujan's psi function and the Euler quotient.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular
Tripartitions for l in {2,3}*, INTEGERS 24 (2024), Article A86, Lemma 3, eq. (6).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

private lemma triangle_three (u : ℕ) :
    (3 * u + 2).choose 2 = 9 * (u + 1).choose 2 + 1 := by
  have h := two_mul_choose_two_succ (3 * u + 1)
  have h' := two_mul_choose_two_succ u
  have he : 3 * u + 1 + 1 = 3 * u + 2 := by omega
  rw [he] at h
  nlinarith

private lemma triangle_residue (t : ℕ) (ht : ¬ 3 ∣ (t + 1).choose 2) : t % 3 = 1 := by
  have h := two_mul_choose_two_succ t
  have hm := congrArg (· % 3) h
  rw [Nat.mul_mod t (t + 1), Nat.add_mod t 1] at hm
  have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at hm <;> omega

private lemma cube_support (n : ℕ) (hn : ¬ 3 ∣ n) :
    coeff n (qEulerProduct 1 ^ 3 + 3 * X * qEulerProduct 9 ^ 3) = 0 := by
  have h9 : 𝔣 9 ^ 3 = expand 9 (by decide) jacobiCubeSeries := by
    rw [qEulerProduct_eq_expand 9 (by decide), ← map_pow, pentagonalSeries_pow_three]
  have h1 : 𝔣 1 ^ 3 = jacobiCubeSeries := by
    rw [qEulerProduct_one, pentagonalSeries_pow_three]
  rw [h1, h9]
  have hmul : 3 * X * expand 9 (by decide) jacobiCubeSeries =
      3 * (expand 9 (by decide) jacobiCubeSeries * X ^ 1) := by ring
  rw [hmul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n ≠ 0 from fun h => hn (h.symm ▸ dvd_zero 3))
  simp only [Nat.succ_eq_add_one, map_add, coeff_ofNat_mul, coeff_mul_X_pow]
  by_cases ht : ∃ t : ℕ, (t + 1).choose 2 = m + 1
  · obtain ⟨t, ht⟩ := ht
    have hr : t % 3 = 1 := triangle_residue t (by rwa [ht])
    let u := t / 3
    have he : t = 3 * u + 1 := by dsimp [u]; omega
    have hm : m = 9 * (u + 1).choose 2 := by
      rw [he, show 3 * u + 1 + 1 = 3 * u + 2 by omega, triangle_three] at ht
      omega
    rw [← ht, coeff_jacobiCubeSeries_triangle, he, hm, coeff_expand_mul,
      coeff_jacobiCubeSeries_triangle]
    push_cast
    rw [pow_add, pow_mul]
    norm_num
    ring
  · rw [coeff_jacobiCubeSeries_eq_zero (by simpa using ht)]
    by_cases hm : 9 ∣ m
    · rw [coeff_expand, ite_eq_left hm]
      rw [coeff_jacobiCubeSeries_eq_zero]
      · simp
      · intro u hu
        apply ht
        refine ⟨3 * u + 1, ?_⟩
        rw [show 3 * u + 1 + 1 = 3 * u + 2 by omega, triangle_three, hu]
        omega
    · rw [coeff_expand_of_not_dvd _ _ _ hm]
      simp

private lemma rescale_support (F : ℤ⟦X⟧) (hF : ∀ n : ℕ, ¬ 3 ∣ n → coeff n F = 0)
    (z : ℂ) (hz : z ^ 3 = 1) :
    rescale z (map (Int.castRingHom ℂ) F) = map (Int.castRingHom ℂ) F := by
  ext n
  rw [coeff_rescale, coeff_map]
  by_cases hn : 3 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [pow_mul, hz, one_pow, one_mul]
  · rw [hF n hn, map_zero, mul_zero]

private lemma nine_cube_support (n : ℕ) (hn : ¬ 3 ∣ n) :
    coeff n (qEulerProduct 9 ^ 3) = 0 := by
  rw [qEulerProduct_eq_expand 9 (by decide), ← map_pow]
  exact coeff_expand_of_not_dvd 9 (by decide) _ (fun h => hn (dvd_trans (by decide) h))

private noncomputable def E (k : ℕ) : ℂ⟦X⟧ :=
  map (Int.castRingHom ℂ) (𝔣 k)

private noncomputable def A : ℂ⟦X⟧ :=
  E 1 ^ 3 + 3 * X * E 9 ^ 3

private lemma scaled_cube (z : ℂ) (hz : z ^ 3 = 1) :
    rescale z (E 1) ^ 3 = A - 3 * C z * X * E 9 ^ 3 := by
  have hA := rescale_support (𝔣 1 ^ 3 + 3 * X * 𝔣 9 ^ 3) cube_support z hz
  have h9 := rescale_support (𝔣 9 ^ 3) nine_cube_support z hz
  simp only [map_add, map_mul, map_pow, map_ofNat, map_X] at hA h9
  rw [h9, rescale_X] at hA
  dsimp [A, E]
  linear_combination hA

open scoped PowerSeries.WithPiTopology in
private lemma blocks_three (f : ℕ → ℂ⟦X⟧) (a : ℂ⟦X⟧) (h : HasProd f a) :
    HasProd (fun n : ℕ => f (3 * n) * f (3 * n + 1) * f (3 * n + 2)) a := by
  have hp := (Nat.divModEquiv 3).symm.hasProd_iff.mpr h
  have hf := hp.prod_fiberwise (fun n => hasProd_fintype (fun i : Fin 3 =>
    f ((Nat.divModEquiv 3).symm (n, i))))
  simpa [Nat.divModEquiv, Fin.prod_univ_succ, mul_comm 3, mul_assoc] using hf

open scoped PowerSeries.WithPiTopology in
private lemma hasProd_scaled (z : ℂ) (k : ℕ) (hk : 0 < k) :
    HasProd (fun n : ℕ => 1 - C (z ^ (k * (n + 1))) * X ^ (k * (n + 1)))
      (rescale z (E k)) := by
  let φ := (rescale z).comp ((map (Int.castRingHom ℂ)).comp (expand k (by omega)).toRingHom)
  have cont : Continuous (φ : ℤ⟦X⟧ → ℂ⟦X⟧) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    by_cases hn : k ∣ n
    · simpa [φ, coeff_rescale, coeff_map, coeff_expand, hn, Pi.mul_apply,
        Function.comp_def, Pi.mul_def] using
        (continuous_const.mul ((continuous_of_discreteTopology
          (f := fun a : ℤ => (a : ℂ))).comp (WithPiTopology.continuous_coeff ℤ (n / k)))).tendsto F
    · simp [φ, coeff_rescale, coeff_expand, hn]
  have h := (WithPiTopology.hasProd_one_sub_X_pow ℤ).map φ cont
  have hv : φ (pentagonalSeries ℤ) = rescale z (E k) := by
    dsimp [φ, E]
    rw [qEulerProduct_eq_expand k (by omega)]
  rw [hv] at h
  simpa [φ, Function.comp_def, map_sub, map_pow, map_mul, expand_X, map_X,
    rescale_X, mul_pow, ← pow_mul] using h

private lemma cubic_factor (z : ℂ) (hz₂ : z ^ 2 + z + 1 = 0) (hz₃ : z ^ 3 = 1)
    (a y : ℂ⟦X⟧) :
    (a - y) * (a - C z * y) * (a - C (z ^ 2) * y) = a ^ 3 - y ^ 3 := by
  have h2 : C z ^ 2 + C z + 1 = (0 : ℂ⟦X⟧) := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg C hz₂
  have h3 : C z ^ 3 = (1 : ℂ⟦X⟧) := by
    simpa only [map_pow, map_one] using congrArg C hz₃
  rw [map_pow]
  linear_combination (a * y ^ 2 - a ^ 2 * y) * h2 + (a * y ^ 2 - y ^ 3) * h3

open scoped PowerSeries.WithPiTopology in
private lemma cubic_norm (z : ℂ) (hz₂ : z ^ 2 + z + 1 = 0) (hz₃ : z ^ 3 = 1) :
    E 1 * rescale z (E 1) * rescale (z ^ 2) (E 1) * E 9 = E 3 ^ 4 := by
  have hzsq : (z ^ 2) ^ 3 = 1 := by rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, hz₃, one_pow]
  have hz4 : (z ^ 2) ^ 2 = z := by
    calc
      (z ^ 2) ^ 2 = z ^ 3 * z := by ring
      _ = z := by rw [hz₃, one_mul]
  have hp1 (r : ℂ) (hr : r ^ 3 = 1) (n : ℕ) : r ^ (3 * n + 1) = r := by
    rw [pow_add, pow_mul, hr, one_pow, pow_one, one_mul]
  have hp2 (r : ℂ) (hr : r ^ 3 = 1) (n : ℕ) : r ^ (3 * n + 2) = r ^ 2 := by
    rw [pow_add, pow_mul, hr, one_pow, one_mul]
  have hp0 (r : ℂ) (hr : r ^ 3 = 1) (n : ℕ) : r ^ (3 * n + 3) = 1 := by
    rw [show 3 * n + 3 = 3 * (n + 1) by omega, pow_mul, hr, one_pow]
  let f (n : ℕ) : ℂ⟦X⟧ := (1 - X ^ (n + 1)) *
    (1 - C (z ^ (n + 1)) * X ^ (n + 1)) *
    (1 - C ((z ^ 2) ^ (n + 1)) * X ^ (n + 1))
  have hf0 (n : ℕ) : f (3 * n) = 1 - X ^ (3 * (3 * n + 1)) := by
    dsimp [f]
    rw [hp1 z hz₃, hp1 (z ^ 2) hzsq]
    have h := cubic_factor z hz₂ hz₃ 1 (X ^ (3 * n + 1))
    rw [one_pow, ← pow_mul, Nat.mul_comm (3 * n + 1) 3] at h
    exact h
  have hf1 (n : ℕ) : f (3 * n + 1) = 1 - X ^ (3 * (3 * n + 2)) := by
    dsimp [f]
    rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega, hp2 z hz₃, hp2 (z ^ 2) hzsq, hz4]
    have h := cubic_factor z hz₂ hz₃ 1 (X ^ (3 * n + 2))
    rw [one_pow, ← pow_mul, Nat.mul_comm (3 * n + 2) 3] at h
    simpa only [mul_right_comm] using h
  have hf2 (n : ℕ) : f (3 * n + 2) = (1 - X ^ (3 * (n + 1))) ^ 3 := by
    dsimp [f]
    rw [show 3 * n + 2 + 1 = 3 * n + 3 by omega, hp0 z hz₃, hp0 (z ^ 2) hzsq]
    simp only [map_one, one_mul, show 3 * n + 3 = 3 * (n + 1) by omega]
    ring
  have h1 := hasProd_scaled 1 1 (by decide)
  have h3 := hasProd_scaled 1 3 (by decide)
  have h9 := hasProd_scaled 1 9 (by decide)
  simp only [one_mul, one_pow, map_one, rescale_one, RingHom.id_apply] at h1 h3 h9
  have hz := hasProd_scaled z 1 (by decide)
  have hz2 := hasProd_scaled (z ^ 2) 1 (by decide)
  simp only [one_mul] at hz hz2
  have hf : HasProd f (E 1 * rescale z (E 1) * rescale (z ^ 2) (E 1)) :=
    (h1.mul hz).mul hz2
  have hleft := (blocks_three f _ hf).mul h9
  have hright := (blocks_three (fun n : ℕ => (1 : ℂ⟦X⟧) - X ^ (3 * (n + 1))) _ h3).mul
    (h3.pow 3)
  have heq : (fun n : ℕ => f (3 * n) * f (3 * n + 1) * f (3 * n + 2) *
      (1 - X ^ (9 * (n + 1)))) =
      (fun n : ℕ => ((1 - X ^ (3 * (3 * n + 1))) *
        (1 - X ^ (3 * (3 * n + 1 + 1))) * (1 - X ^ (3 * (3 * n + 2 + 1)))) *
        (1 - X ^ (3 * (n + 1))) ^ 3) := by
    funext n
    rw [hf0, hf1, hf2]
    have hA : 3 * (3 * n + 1 + 1) = 3 * (3 * n + 2) := by omega
    have hB : 3 * (3 * n + 2 + 1) = 9 * (n + 1) := by omega
    rw [hA, hB]
    ring
  rw [heq] at hleft
  have h := hleft.unique hright
  simpa only [← pow_succ'] using h

private lemma first_dissection :
    qEulerProduct 3 ^ 12 = qEulerProduct 1 ^ 3 * qEulerProduct 9 ^ 3 *
      (qEulerProduct 1 ^ 6 + 9 * X * qEulerProduct 1 ^ 3 * qEulerProduct 9 ^ 3 +
        27 * X ^ 2 * qEulerProduct 9 ^ 6) := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hz : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hz₃ : z ^ 3 = 1 := hz.pow_eq_one
  have hz₂ : z ^ 2 + z + 1 = 0 := by
    have h := hz.geom_sum_eq_zero (by decide)
    simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using h
  have hzsq : (z ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, hz₃, one_pow]
  have hn := congrArg (fun F : ℂ⟦X⟧ => F ^ 3) (cubic_norm z hz₂ hz₃)
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul] at hn
  norm_num only [Nat.reduceMul] at hn
  rw [scaled_cube z hz₃, scaled_cube (z ^ 2) hzsq] at hn
  have hf := cubic_factor z hz₂ hz₃ A (3 * X * E 9 ^ 3)
  have hA : E 1 ^ 3 = A - 3 * X * E 9 ^ 3 := by dsimp [A]; ring
  rw [hA] at hn
  have he : E 3 ^ 12 = E 1 ^ 3 * E 9 ^ 3 *
      (E 1 ^ 6 + 9 * X * E 1 ^ 3 * E 9 ^ 3 + 27 * X ^ 2 * E 9 ^ 6) := by
    dsimp [A] at hn hf
    linear_combination -hn + E 9 ^ 3 * hf
  apply (map_injective (Int.castRingHom ℂ) Int.cast_injective)
  simpa only [map_mul, map_pow, map_add, map_ofNat, map_X, E] using he

private lemma psi_dissection :
    𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18 =
      𝔣 1 * (𝔣 6 * 𝔣 9 ^ 3 + X * 𝔣 3 * 𝔣 18 ^ 3) := by
  let q (τ : UpperHalfPlane) := Function.Periodic.qParam 1 (τ : ℂ)
  let e (k : ℕ) (τ : UpperHalfPlane) := eulerFunction (q τ ^ k)
  have hE (k : ℕ) (hk : k ≠ 0) (τ : UpperHalfPlane) :
      HasSum (fun n : ℕ => coeff n (E k) * q τ ^ n) (e k τ) := by
    have hq : ‖q τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hkq : ‖q τ ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq hk
    have inj : Function.Injective (fun j : ℤ => k * pentagonal j) :=
      (mul_right_injective₀ hk).comp pentagonal_injective
    apply (inj.hasSum_iff ?_).mp
    · refine (hasSum_eulerFunction_pentagonal hkq).congr_fun fun j => ?_
      simp only [Function.comp_apply, E, qEulerProduct_eq_expand k hk, coeff_map,
        coeff_expand_mul, coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, pow_mul,
        map_pow, map_neg, map_one]
    · intro n hn
      by_cases hd : k ∣ n
      · obtain ⟨m, rfl⟩ := hd
        have hm : m ∉ Set.range pentagonal := by
          rintro ⟨j, hj⟩
          exact hn ⟨j, congrArg (k * ·) hj⟩
        simp [E, qEulerProduct_eq_expand k hk, coeff_map, coeff_expand_mul,
          coeff_pentagonalSeries_eq_zero _ hm]
      · simp [E, qEulerProduct_eq_expand k hk, coeff_expand_of_not_dvd _ _ _ hd]
  let mul_sum := ModularCurve.hasSum_qParam_mul 1 one_pos
  have h22 := mul_sum _ _ _ _ (hE 2 (by decide)) (hE 2 (by decide))
  have h99 := mul_sum _ _ _ _ (hE 9 (by decide)) (hE 9 (by decide))
  have h999 := mul_sum _ _ _ _ h99 (hE 9 (by decide))
  have h1818 := mul_sum _ _ _ _ (hE 18 (by decide)) (hE 18 (by decide))
  have h181818 := mul_sum _ _ _ _ h1818 (hE 18 (by decide))
  have hX (τ : UpperHalfPlane) : HasSum (fun n : ℕ => coeff n (X : ℂ⟦X⟧) * q τ ^ n) (q τ) := by
    simpa +contextual [coeff_X, apply_ite, ite_mul] using hasSum_ite_eq (1 : ℕ) (q τ)
  have hlhs := mul_sum _ _ _ _
    (mul_sum _ _ _ _ (mul_sum _ _ _ _ h22 (hE 3 (by decide))) (hE 9 (by decide)))
    (hE 18 (by decide))
  have hterm := mul_sum _ _ _ _ (hE 6 (by decide)) h999
  have hcor := mul_sum _ _ _ _ (mul_sum _ _ _ _ hX (hE 3 (by decide))) h181818
  have hadd (τ : UpperHalfPlane) := (hterm τ).add (hcor τ)
  have hsumadd (τ : UpperHalfPlane) : HasSum
      (fun n : ℕ => coeff n (E 6 * (E 9 * E 9 * E 9) +
        X * E 3 * (E 18 * E 18 * E 18)) * q τ ^ n)
      (e 6 τ * (e 9 τ * e 9 τ * e 9 τ) + q τ * e 3 τ * (e 18 τ * e 18 τ * e 18 τ)) := by
    simpa only [map_add, add_mul] using hadd τ
  have hrhs := mul_sum _ _ _ _ (hE 1 (by decide)) hsumadd
  have heq (τ : UpperHalfPlane) :
      e 2 τ ^ 2 * e 3 τ * e 9 τ * e 18 τ =
        e 1 τ * (e 6 τ * e 9 τ ^ 3 + q τ * e 3 τ * e 18 τ ^ 3) := by
    have hq : ‖q τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hnorm (k : ℕ) (hk : k ≠ 0) : ‖q τ ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq hk
    have hn (k : ℕ) (hk : k ≠ 0) : e k τ ≠ 0 := by
      dsimp [e]
      rw [eulerFunction_eq_tprod (hnorm k hk)]
      simp only [sub_eq_add_neg]
      apply tprod_one_add_ne_zero_of_summable
      · intro n
        rw [← sub_eq_add_neg]
        apply sub_ne_zero.mpr
        intro h
        have hlt : ‖(q τ ^ k) ^ (n + 1)‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) (hnorm k hk) (Nat.succ_ne_zero n)
        simp [← h] at hlt
      · simpa [norm_pow, pow_succ', norm_mul] using
          (summable_geometric_of_lt_one (norm_nonneg (q τ ^ k)) (hnorm k hk)).mul_left
            ‖q τ ^ k‖
    have h := ramanujanPsi_three_dissection (q τ) hq
    have hraw (k : ℕ) (hk : k ≠ 0) :
        QPochhammer.qPochhammerInfRaw (q τ ^ k) (q τ ^ k) = e k τ := by
      rw [QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hnorm k hk)]
    have hraw1 : QPochhammer.qPochhammerInfRaw (q τ) (q τ) = e 1 τ := by
      simpa only [pow_one] using hraw 1 (by decide)
    rw [hraw1, hraw 2 (by decide), hraw 3 (by decide),
      hraw 6 (by decide), hraw 9 (by decide), hraw 18 (by decide)] at h
    field_simp [hn 1 (by decide), hn 3 (by decide), hn 9 (by decide), hn 18 (by decide)] at h
    linear_combination h
  let F := E 2 ^ 2 * E 3 * E 9 * E 18 -
    E 1 * (E 6 * E 9 ^ 3 + X * E 3 * E 18 ^ 3)
  have hF (τ : UpperHalfPlane) : HasSum (fun n : ℕ => coeff n F * q τ ^ n) 0 := by
    simpa only [F, map_sub, sub_mul, ← pow_two, ← pow_succ, heq τ, sub_self] using
      (hlhs τ).sub (hrhs τ)
  have hzero : UpperHalfPlane.cuspFunction 1 (0 : UpperHalfPlane → ℂ) = 0 := by
    simp [UpperHalfPlane.cuspFunction, Pi.zero_comp, Function.Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (0 : UpperHalfPlane → ℂ)) 0 :=
    hzero ▸ analyticAt_const
  have hz : F = 0 := by
    ext n
    have hc := UpperHalfPlane.qExpansion_coeff_unique (h := 1) (c := fun n => coeff n F)
      (f := (0 : ContinuousMap UpperHalfPlane ℂ)) one_pos han (fun τ => by
        simpa only [smul_eq_mul, ContinuousMap.coe_zero, Pi.zero_apply, q] using hF τ) n
    simpa only [ContinuousMap.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] using hc
  apply (map_injective (Int.castRingHom ℂ) Int.cast_injective)
  have h := sub_eq_zero.mp hz
  simpa only [F, E, map_mul, map_pow, map_add, map_X] using h

private lemma explicit_cube_dissection :
    (qEulerProduct 1 ^ 3 + 3 * X * qEulerProduct 9 ^ 3) *
      (qEulerProduct 3 * qEulerProduct 6 ^ 2 * qEulerProduct 9 ^ 3 * qEulerProduct 18 ^ 3) =
        qEulerProduct 6 ^ 3 * qEulerProduct 9 ^ 9 +
          4 * X ^ 3 * qEulerProduct 3 ^ 3 * qEulerProduct 18 ^ 9 := by
  have hφ := qEulerProduct_sq_div_three_dissection
  have hψ := psi_dissection
  have hs := congrArg (fun F : ℤ⟦X⟧ => F ^ 2) hφ
  have hn : 𝔣 1 ≠ 0 := by
    intro h
    have hc := constantCoeff_qEulerProduct (k := 1) (by decide)
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  apply mul_left_cancel₀ hn
  linear_combination (𝔣 3 * 𝔣 9 * 𝔣 18) * hs +
    (𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 3 * 𝔣 18 ^ 3) ^ 2 * hψ

private lemma second_dissection :
    𝔣 3 ^ 14 * 𝔣 6 ^ 4 * 𝔣 9 ^ 3 * 𝔣 18 ^ 6 =
      𝔣 1 ^ 3 * (𝔣 6 ^ 6 * 𝔣 9 ^ 18 + 3 * X * 𝔣 3 * 𝔣 6 ^ 5 * 𝔣 9 ^ 15 * 𝔣 18 ^ 3 +
        9 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 12 * 𝔣 18 ^ 6 +
        8 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 9 * 𝔣 18 ^ 9 +
        12 * X ^ 4 * 𝔣 3 ^ 4 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 12 +
        16 * X ^ 6 * 𝔣 3 ^ 6 * 𝔣 18 ^ 18) := by
  have h1 := first_dissection
  have hd := explicit_cube_dissection
  linear_combination (𝔣 3 ^ 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 3 * 𝔣 18 ^ 6) * h1 +
    (𝔣 1 ^ 3 * ((𝔣 1 ^ 3 + 3 * X * 𝔣 9 ^ 3) *
      (𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3) +
      (𝔣 6 ^ 3 * 𝔣 9 ^ 9 + 4 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9) +
      3 * X * 𝔣 9 ^ 3 * (𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3))) * hd

/-- **The 3-dissection of $1/f_1^3$.** For $k \ge 1$ let $f_k = \prod_{m \ge 1} (1 - q^{km})$ be
the Euler product, an integer power series in $q$. Then
$$
f_3^{12} = f_1^3 f_9^3 \bigl(f_1^6 + 9q f_1^3 f_9^3 + 27q^2 f_9^6\bigr)
$$
and
$$
f_3^{14} f_6^4 f_9^3 f_{18}^6 = f_1^3 \bigl(f_6^6 f_9^{18} + 3q f_3 f_6^5 f_9^{15} f_{18}^3 +
9q^2 f_3^2 f_6^4 f_9^{12} f_{18}^6 + 8q^3 f_3^3 f_6^3 f_9^9 f_{18}^9 +
12q^4 f_3^4 f_6^2 f_9^6 f_{18}^{12} + 16q^6 f_3^6 f_{18}^{18}\bigr).
$$

Since each $f_k$ has constant term $1$ and so is invertible, these are the identities
$1/f_1^3 = (f_9^3/f_3^{12})(f_1^6 + 9q f_1^3 f_9^3 + 27q^2 f_9^6)$ and
$1/f_1^3 = f_6^2 f_9^{15}/(f_3^{14} f_{18}^6) + 3q f_6 f_9^{12}/(f_3^{13} f_{18}^3) +
9q^2 f_9^9/f_3^{12} + 8q^3 f_9^6 f_{18}^3/(f_3^{11} f_6) +
12q^4 f_9^3 f_{18}^6/(f_3^{10} f_6^2) + 16q^6 f_{18}^{12}/(f_3^8 f_6^4 f_9^3)$, multiplied by
$f_1^3 f_3^{12}$ and by $f_1^3 f_3^{14} f_6^4 f_9^3 f_{18}^6$ respectively.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Lemma 3, eq. (6) (`integers-2024-A86-lem-3`). -/
public theorem one_div_f1_cube_three_dissection :
    𝔣 3 ^ 12 = 𝔣 1 ^ 3 * 𝔣 9 ^ 3 *
        (𝔣 1 ^ 6 + 9 * X * 𝔣 1 ^ 3 * 𝔣 9 ^ 3 + 27 * X ^ 2 * 𝔣 9 ^ 6) ∧
      𝔣 3 ^ 14 * 𝔣 6 ^ 4 * 𝔣 9 ^ 3 * 𝔣 18 ^ 6 =
        𝔣 1 ^ 3 * (𝔣 6 ^ 6 * 𝔣 9 ^ 18 + 3 * X * 𝔣 3 * 𝔣 6 ^ 5 * 𝔣 9 ^ 15 * 𝔣 18 ^ 3 +
          9 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 12 * 𝔣 18 ^ 6 +
          8 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 9 * 𝔣 18 ^ 9 +
          12 * X ^ 4 * 𝔣 3 ^ 4 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 12 +
          16 * X ^ 6 * 𝔣 3 ^ 6 * 𝔣 18 ^ 18) := by
  exact ⟨first_dissection, second_dissection⟩

end

end MetaMathlibExt
