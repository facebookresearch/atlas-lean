/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendPartitions
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Tactic.Abel
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductModThree

/-!
# Congruence modulo three for PEND partitions

Proves Sellers' congruence `pendCount (27 * n + 19) ≡ 0 [MOD 3]` for every natural number `n`.
It also proves the 3-dissection `f1_f2_dissection` of `f_1 f_2` that the proof uses.
The analytic psi and Euler-product dissections are transferred to integer power series.
The factorization of the series at $9n+1$, adapted from `PendInternalCongruence`, gives
both the vanishing at $27n+19$ and the reduction of $27n+10$ to $3n+1$ modulo three.

## References

James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

open PowerSeries

local notation "R" => (ZMod 3)⟦X⟧

namespace MetaMathlibExt

private noncomputable def eulerVar : Option ℕ → ℤ⟦X⟧
  | none => X
  | some k => qEulerProduct (k + 1)

private noncomputable def analyticVar (q : ℂ) : Option ℕ → ℂ
  | none => q
  | some k => eulerFunction (q ^ (k + 1))

private theorem eulerPolynomial_zero (p : MvPolynomial (Option ℕ) ℤ)
    (hp : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (analyticVar q) p = 0) :
    MvPolynomial.eval₂Hom C eulerVar p = 0 := by
  have hs : ∀ τ : UpperHalfPlane,
      HasSum (fun n => ((coeff n (MvPolynomial.eval₂Hom C eulerVar p) : ℤ) : ℂ) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n)
        (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
          (analyticVar (Function.Periodic.qParam 1 (τ : ℂ))) p) := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro τ
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      refine (hasSum_ite_eq (0 : ℕ) (c : ℂ)).congr_fun fun n => ?_
      rw [coeff_C]
      by_cases hn : n = 0 <;> simp [hn]
    | add p q ihp ihq =>
      intro τ
      simpa only [map_add, Int.cast_add, add_mul] using (ihp τ).add (ihq τ)
    | mul_X p i ih =>
      have hi : ∀ τ : UpperHalfPlane,
          HasSum (fun n => ((coeff n (eulerVar i) : ℤ) : ℂ) *
            Function.Periodic.qParam 1 (τ : ℂ) ^ n)
            (analyticVar (Function.Periodic.qParam 1 (τ : ℂ)) i) := by
        intro τ
        cases i with
        | none =>
          simpa +contextual [eulerVar, analyticVar, coeff_X, apply_ite, ite_mul] using
            hasSum_ite_eq (1 : ℕ) (Function.Periodic.qParam 1 (τ : ℂ))
        | some k =>
          rw [eulerVar, qEulerProduct_eq_expand (k + 1) (by omega)]
          have inj : Function.Injective ((k + 1) * ·) :=
            mul_right_injective₀ (by omega)
          apply (inj.hasSum_iff ?_).mp
          · have hnorm : ‖Function.Periodic.qParam 1 (τ : ℂ) ^ (k + 1)‖ < 1 := by
              rw [norm_pow]
              exact pow_lt_one₀ (norm_nonneg _)
                (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos) (by omega)
            refine (hasSum_eulerFunction_pentagonalSeries hnorm).congr_fun fun n => ?_
            simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
            by_cases hn : n ∈ Set.range pentagonal
            · obtain ⟨j, rfl⟩ := hn
              simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
            · simp [coeff_pentagonalSeries_eq_zero _ hn]
          · intro n hn
            have hdiv : ¬ k + 1 ∣ n := by simpa [dvd_def, eq_comm] using hn
            simp [coeff_expand_of_not_dvd _ _ _ hdiv]
      intro τ
      have hm := ModularCurve.hasSum_qParam_mul 1 one_pos
        (map (Int.castRingHom ℂ) (MvPolynomial.eval₂Hom C eulerVar p))
        (map (Int.castRingHom ℂ) (eulerVar i))
        (fun τ => MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
          (analyticVar (Function.Periodic.qParam 1 (τ : ℂ))) p)
        (fun τ => analyticVar (Function.Periodic.qParam 1 (τ : ℂ)) i)
        (by simpa [coeff_map] using ih) (by simpa [coeff_map] using hi) τ
      simpa [map_mul, MvPolynomial.eval₂Hom_X', ← map_mul, coeff_map] using hm
  ext n
  have ha : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (0 : C(UpperHalfPlane, ℂ))) 0 := by
    have hz : UpperHalfPlane.cuspFunction 1 (0 : C(UpperHalfPlane, ℂ)) = 0 := by
      simp [UpperHalfPlane.cuspFunction, Pi.zero_comp]
    rw [hz]
    exact analyticAt_const
  have hzero := UpperHalfPlane.qExpansion_coeff_unique (0 : C(UpperHalfPlane, ℂ)) one_pos ha
    (fun τ => by
      have h := hp _ (Function.Periodic.qParam_ne_zero _)
        (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
      simpa [smul_eq_mul, h] using hs τ) n
  change coeff n (MvPolynomial.eval₂ C eulerVar p) = 0
  exact Int.cast_injective (α := ℂ) (by simpa only [ContinuousMap.coe_zero,
    UpperHalfPlane.qExpansion_zero, map_zero, Int.cast_zero] using hzero)

private theorem rawProduct_ne (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInfRaw a q ≠ 0 := by
  rw [QPochhammer.qPochhammerInfRaw_eq_tprod]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n
    rw [← sub_eq_add_neg]
    apply sub_ne_zero.mpr
    intro h
    have hn : ‖a * q ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc
        ‖a‖ * ‖q‖ ^ n ≤ ‖a‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg a)
        _ < 1 := by simpa using ha
    rw [← h, norm_one] at hn
    exact lt_irrefl _ hn
  · simpa [norm_mul, norm_pow] using
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖)

private theorem analytic_dissections (q : ℂ) (hq : ‖q‖ < 1) :
    let f : ℕ → ℂ := fun k => eulerFunction (q ^ k)
    f 2 ^ 2 * f 3 * f 9 * f 18 = f 1 * f 6 * f 9 ^ 3 + q * f 1 * f 3 * f 18 ^ 3 ∧
    f 1 * f 2 * f 3 * f 6 * f 9 ^ 2 * f 18 ^ 2 = f 6 ^ 2 * f 9 ^ 6 -
      q * f 3 * f 6 * f 9 ^ 3 * f 18 ^ 3 - 2 * q ^ 2 * f 3 ^ 2 * f 18 ^ 6 := by
  intro f
  have hpow (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hk
  have he (k : ℕ) (hk : k ≠ 0) :
      f k = QPochhammer.qPochhammerInfRaw (q ^ k) (q ^ k) := by
    simp only [f, eulerFunction_eq_tprod (hpow k hk),
      QPochhammer.qPochhammerInfRaw_eq_tprod, ← pow_succ']
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := by
    rw [he k hk]
    exact rawProduct_ne _ _ (hpow k hk) (hpow k hk)
  have hψ : f 2 ^ 2 / f 1 = f 6 * f 9 ^ 2 / (f 3 * f 18) + q * f 18 ^ 2 / f 9 := by
    simpa only [he 1 (by decide), he 2 (by decide), he 3 (by decide), he 6 (by decide),
      he 9 (by decide), he 18 (by decide), pow_one] using ramanujanPsi_three_dissection q hq
  have hd : f 1 * f 2 = f 6 * f 9 ^ 4 / (f 3 * f 18 ^ 2) - q * f 9 * f 18 -
      2 * q ^ 2 * f 3 * f 18 ^ 4 / (f 6 * f 9 ^ 2) := by
    simpa only [he 1 (by decide), he 2 (by decide), he 3 (by decide), he 6 (by decide),
      he 9 (by decide), he 18 (by decide), pow_one] using
        qPochhammer_three_dissection_product_one_two q hq
  constructor
  · field_simp [hn 1 (by decide), hn 3 (by decide), hn 9 (by decide), hn 18 (by decide)] at hψ
    linear_combination hψ
  · field_simp [hn 3 (by decide), hn 6 (by decide), hn 9 (by decide), hn 18 (by decide)] at hd
    linear_combination hd

private theorem formal_dissections :
    qEulerProduct 2 ^ 2 * qEulerProduct 3 * qEulerProduct 9 * qEulerProduct 18 =
      qEulerProduct 1 * qEulerProduct 6 * qEulerProduct 9 ^ 3 +
        X * qEulerProduct 1 * qEulerProduct 3 * qEulerProduct 18 ^ 3 ∧
    qEulerProduct 1 * qEulerProduct 2 * qEulerProduct 3 * qEulerProduct 6 *
        qEulerProduct 9 ^ 2 * qEulerProduct 18 ^ 2 =
      qEulerProduct 6 ^ 2 * qEulerProduct 9 ^ 6 -
        X * qEulerProduct 3 * qEulerProduct 6 * qEulerProduct 9 ^ 3 * qEulerProduct 18 ^ 3 -
        2 * X ^ 2 * qEulerProduct 3 ^ 2 * qEulerProduct 18 ^ 6 := by
  let f (k : ℕ) : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X (some (k - 1))
  let x : MvPolynomial (Option ℕ) ℤ := MvPolynomial.X none
  constructor
  · have h := eulerPolynomial_zero (f 2 ^ 2 * f 3 * f 9 * f 18 -
        (f 1 * f 6 * f 9 ^ 3 + x * f 1 * f 3 * f 18 ^ 3)) (fun q _ hq => by
      simpa [f, x, analyticVar, sub_eq_zero] using (analytic_dissections q hq).1)
    simpa [f, x, eulerVar, sub_eq_zero] using h
  · have h := eulerPolynomial_zero (f 1 * f 2 * f 3 * f 6 * f 9 ^ 2 * f 18 ^ 2 -
        (f 6 ^ 2 * f 9 ^ 6 - x * f 3 * f 6 * f 9 ^ 3 * f 18 ^ 3 -
          2 * x ^ 2 * f 3 ^ 2 * f 18 ^ 6)) (fun q _ hq => by
      simpa [f, x, analyticVar, sub_eq_zero] using (analytic_dissections q hq).2)
    simpa [f, x, eulerVar, sub_eq_zero] using h

open QEulerProductModThree
open QEulerProductModThree renaming euler → e, eulerUnit → u, coe_eulerUnit → coe_u,
  eulerUnit_cube → u_cube, eulerUnit_expand → u_expand

private noncomputable def pendSeries : R :=
  map (Int.castRingHom (ZMod 3)) (mk fun n => (pendCount n : ℤ))

private theorem e_ne (k : ℕ) (hk : 1 ≤ k) : e k ≠ 0 := by
  rw [← coe_u k hk]
  exact Units.ne_zero _

private theorem pendSeries_reduction :
    e 3 * e 6 * pendSeries = e 1 ^ 2 * e 2 * e 4 ^ 2 := by
  have hg : e 1 * e 4 * e 6 * pendSeries = e 2 * e 12 := by
    simpa only [e, pendSeries, map_mul] using
      congrArg (map (Int.castRingHom (ZMod 3))) pendCount_generatingFunction
  apply mul_left_cancel₀ (e_ne 12 (by decide))
  calc
    e 12 * (e 3 * e 6 * pendSeries) =
        e 1 ^ 2 * e 4 ^ 2 * (e 1 * e 4 * e 6 * pendSeries) := by
      rw [← euler_cube 4 (by decide), ← euler_cube 1 (by decide)]
      ring
    _ = e 1 ^ 2 * e 4 ^ 2 * (e 2 * e 12) := by rw [hg]
    _ = e 12 * (e 1 ^ 2 * e 2 * e 4 ^ 2) := by ring

private theorem divide_identity (a b c d : (R)ˣ) (x : R)
    (h : (a : R) = (b : R) + x * (c : R)) :
    ((a / d : (R)ˣ) : R) =
      ((b / d : (R)ˣ) : R) +
        x * ((c / d : (R)ˣ) : R) := by
  simp only [div_eq_mul_inv, Units.val_mul]
  rw [h]
  ring

private theorem psi_dissection :
    ((u 2 ^ 2 / u 1 : (R)ˣ) : R) =
      ((u 6 * u 9 ^ 2 / (u 3 * u 18) : (R)ˣ) : R) +
        X * ((u 18 ^ 2 / u 9 : (R)ˣ) : R) := by
  have h : ((u 2 ^ 2 * u 3 * u 9 * u 18 : (R)ˣ) : R) =
      ((u 1 * u 6 * u 9 ^ 3 : (R)ˣ) : R) +
        X * ((u 1 * u 3 * u 18 ^ 3 : (R)ˣ) : R) := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_u 1 (by decide),
      coe_u 2 (by decide), coe_u 3 (by decide), coe_u 6 (by decide), coe_u 9 (by decide),
      coe_u 18 (by decide), e, map_add, map_mul, map_pow, map_X, mul_assoc] using
        congrArg (map (Int.castRingHom (ZMod 3))) formal_dissections.1
  have hd := divide_identity _ _ _ (u 1 * u 3 * u 9 * u 18) X h
  simpa [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc] using hd

private theorem divide_three_identity (a b c d v : (R)ˣ)
    (x y : R)
    (h : (a : R) = (b : R) +
      x * (c : R) + y * (d : R)) :
    ((a / v : (R)ˣ) : R) =
      ((b / v : (R)ˣ) : R) +
        x * ((c / v : (R)ˣ) : R) +
        y * ((d / v : (R)ˣ) : R) := by
  simp only [div_eq_mul_inv, Units.val_mul]
  rw [h]
  ring

private theorem product_dissection :
    ((u 1 * u 2 : (R)ˣ) : R) =
      ((u 6 * u 9 ^ 4 / (u 3 * u 18 ^ 2) : (R)ˣ) : R) -
        X * ((u 9 * u 18 : (R)ˣ) : R) +
        X ^ 2 * ((u 3 * u 18 ^ 4 / (u 6 * u 9 ^ 2) : (R)ˣ) : R) := by
  have hm : (-2 : R) = 1 := by
    have hc : C (2 : ZMod 3) = (2 : R) := by
      rw [show (2 : ZMod 3) = 1 + 1 by decide, map_add, map_one]
      ring
    simpa only [map_neg, hc, map_one] using
      congrArg (C : ZMod 3 →+* R) (show (-2 : ZMod 3) = 1 by decide)
  have hr : e 1 * e 2 * e 3 * e 6 * e 9 ^ 2 * e 18 ^ 2 = e 6 ^ 2 * e 9 ^ 6 -
      X * e 3 * e 6 * e 9 ^ 3 * e 18 ^ 3 + X ^ 2 * e 3 ^ 2 * e 18 ^ 6 := by
    simpa only [e, map_mul, map_sub, map_add, map_neg, map_pow, map_X, map_ofNat, sub_eq_add_neg,
      ← neg_mul, hm, one_mul] using
        congrArg (map (Int.castRingHom (ZMod 3))) formal_dissections.2
  have h : ((u 1 * u 2 * u 3 * u 6 * u 9 ^ 2 * u 18 ^ 2 : (R)ˣ) :
      R) = ((u 6 ^ 2 * u 9 ^ 6 : (R)ˣ) : R) +
      (-X) * ((u 3 * u 6 * u 9 ^ 3 * u 18 ^ 3 : (R)ˣ) : R) +
      X ^ 2 * ((u 3 ^ 2 * u 18 ^ 6 : (R)ˣ) : R) := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_u 1 (by decide),
      coe_u 2 (by decide), coe_u 3 (by decide), coe_u 6 (by decide), coe_u 9 (by decide),
      coe_u 18 (by decide), sub_eq_add_neg, neg_mul, mul_assoc] using hr
  have hd := divide_three_identity _ _ _ _ (u 3 * u 6 * u 9 ^ 2 * u 18 ^ 2) (-X) (X ^ 2) h
  simpa [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg] using hd

private noncomputable def psi : Rˣ := u 2 ^ 2 / u 1

private noncomputable def psiA : Rˣ := u 2 * u 3 ^ 2 / (u 1 * u 6)

private noncomputable def psiB : Rˣ := u 6 ^ 2 / u 3

private noncomputable def productA : Rˣ := u 2 * u 3 ^ 4 / (u 1 * u 6 ^ 2)

private noncomputable def productB : Rˣ := u 3 * u 6

private noncomputable def productC : Rˣ := u 1 * u 6 ^ 4 / (u 2 * u 3 ^ 2)

private theorem psi_split : (psi : R) = triple (psiA : R) + X * triple (psiB : R) := by
  have ha : Units.map triple.toMonoidHom psiA = u 6 * u 9 ^ 2 / (u 3 * u 18) := by
    simp only [triple, psiA, map_mul, map_pow, map_div, ← u_expand 3 2 (by decide) (by decide),
      ← u_expand 3 3 (by decide) (by decide), ← u_expand 3 1 (by decide) (by decide),
      ← u_expand 3 6 (by decide) (by decide)]
  have hb : Units.map triple.toMonoidHom psiB = u 18 ^ 2 / u 9 := by
    simp only [triple, psiB, map_pow, map_div, ← u_expand 3 6 (by decide) (by decide),
      ← u_expand 3 3 (by decide) (by decide)]
  simpa [psi, ← ha, ← hb, Units.coe_map] using psi_dissection

private theorem product_split : ((u 1 * u 2 : Rˣ) : R) =
    triple (productA : R) - X * triple (productB : R) + X ^ 2 * triple (productC : R) := by
  have ha : Units.map triple.toMonoidHom productA = u 6 * u 9 ^ 4 / (u 3 * u 18 ^ 2) := by
    simp only [triple, productA, map_mul, map_pow, map_div,
      ← u_expand 3 2 (by decide) (by decide), ← u_expand 3 3 (by decide) (by decide),
      ← u_expand 3 1 (by decide) (by decide), ← u_expand 3 6 (by decide) (by decide)]
  have hb : Units.map triple.toMonoidHom productB = u 9 * u 18 := by
    simp only [triple, productB, map_mul, ← u_expand 3 3 (by decide) (by decide),
      ← u_expand 3 6 (by decide) (by decide)]
  have hc : Units.map triple.toMonoidHom productC = u 3 * u 18 ^ 4 / (u 6 * u 9 ^ 2) := by
    simp only [triple, productC, map_mul, map_pow, map_div,
      ← u_expand 3 1 (by decide) (by decide), ← u_expand 3 6 (by decide) (by decide),
      ← u_expand 3 2 (by decide) (by decide), ← u_expand 3 3 (by decide) (by decide)]
  simpa [← ha, ← hb, ← hc, Units.coe_map] using product_dissection

private theorem pendSeries_psi : pendSeries = ((psi * (u 4 ^ 2 / u 2) / u 6 : Rˣ) : R) := by
  have h : ((u 3 * u 6 : Rˣ) : R) * pendSeries = ((u 1 ^ 2 * u 2 * u 4 ^ 2 : Rˣ) : R) := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, coe_u 1 (by decide),
      coe_u 2 (by decide), coe_u 3 (by decide), coe_u 4 (by decide), coe_u 6 (by decide),
      mul_assoc] using pendSeries_reduction
  have hg : u 1 ^ 2 * u 2 * u 4 ^ 2 =
      (u 3 * u 6) * (psi * (u 4 ^ 2 / u 2) / u 6) := by
    rw [← u_cube 1 (by decide)]
    unfold psi
    simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  apply mul_left_cancel₀ (Units.ne_zero (u 3 * u 6))
  rw [h, ← Units.val_mul, ← hg]


private theorem slice_triple (r : ℕ) (f : R) (hr : r < 3) :
    slice r (triple f) = if r = 0 then f else 0 := by
  simpa using slice_shift r 0 f hr (by decide)

private theorem slice_X (r : ℕ) (f : R) (hr : r < 3) :
    slice r (X * triple f) = if r = 1 then f else 0 := by
  simpa using slice_shift r 1 f hr (by decide)

private theorem slice_one : slice 1 pendSeries = ((u 2 * u 4 * u 18 / (u 3 * u 12) : Rˣ) : R) := by
  have hψ : Units.map double.toMonoidHom psi = u 4 ^ 2 / u 2 := by
    simp only [double, psi, map_pow, map_div, ← u_expand 2 2 (by decide) (by decide),
      ← u_expand 2 1 (by decide) (by decide)]
  have hψv : double (psi : R) = ((u 4 ^ 2 / u 2 : Rˣ) : R) := by
    simpa [Units.coe_map] using congrArg Units.val hψ
  have hi : Units.map triple.toMonoidHom (u 2)⁻¹ = (u 6)⁻¹ := by
    simp only [triple, map_inv, ← u_expand 3 2 (by decide) (by decide)]
  have hiv : triple (((u 2)⁻¹ : Rˣ) : R) = (((u 6)⁻¹ : Rˣ) : R) := by
    simpa [Units.coe_map] using congrArg Units.val hi
  have hp : pendSeries = (psi : R) * double (psi : R) * triple (((u 2)⁻¹ : Rˣ) : R) := by
    calc
      pendSeries = (psi : R) * ((u 4 ^ 2 / u 2 : Rˣ) : R) * (((u 6)⁻¹ : Rˣ) : R) := by
        rw [pendSeries_psi]
        simp only [div_eq_mul_inv, Units.val_mul]
      _ = _ := by rw [hψv, hiv]
  have hd : double (psi : R) = triple (double (psiA : R)) + X ^ 2 * triple (double (psiB : R)) := by
    simpa only [map_add, map_mul, double, triple, expand_X, ← expand_mul] using
      congrArg double psi_split
  let a : R := psiA
  let b : R := psiB
  let c : R := double (psiA : R)
  let d : R := double (psiB : R)
  let v : R := ((u 2)⁻¹ : Rˣ)
  have hseries : pendSeries = triple (a * c * v) + X * triple (b * c * v) +
      X ^ 2 * triple (a * d * v) + triple (X * (b * d * v)) := by
    rw [hp, hd, psi_split]
    simp only [a, b, c, d, v, map_mul, triple, expand_X]
    ring
  have hslice : slice 1 pendSeries = b * c * v := by
    rw [hseries]
    simp only [map_add]
    rw [slice_triple 1 (a * c * v) (by decide),
      slice_X 1 (b * c * v) (by decide), slice_shift 1 2 (a * d * v) (by decide) (by decide),
      slice_triple 1 (X * (b * d * v)) (by decide)]
    simp
  have hA : Units.map double.toMonoidHom psiA = u 4 * u 6 ^ 2 / (u 2 * u 12) := by
    simp only [double, psiA, map_mul, map_pow, map_div, ← u_expand 2 2 (by decide) (by decide),
      ← u_expand 2 3 (by decide) (by decide), ← u_expand 2 1 (by decide) (by decide),
      ← u_expand 2 6 (by decide) (by decide)]
  have hAv : c = ((u 4 * u 6 ^ 2 / (u 2 * u 12) : Rˣ) : R) := by
    simpa [c, Units.coe_map] using congrArg Units.val hA
  have hg : psiB * (u 4 * u 6 ^ 2 / (u 2 * u 12)) * (u 2)⁻¹ =
      u 2 * u 4 * u 18 / (u 3 * u 12) := by
    unfold psiB
    rw [← u_cube 6 (by decide), ← u_cube 2 (by decide)]
    simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  rw [hslice, hAv]
  change (psiB : R) * ((u 4 * u 6 ^ 2 / (u 2 * u 12) : Rˣ) : R) * (((u 2)⁻¹ : Rˣ) : R) = _
  rw [← Units.val_mul, ← Units.val_mul, hg]

private theorem double_dissection (a b c : R) :
    double (triple a - X * triple b + X ^ 2 * triple c) =
      triple (double a) - X ^ 2 * triple (double b) + X ^ 4 * triple (double c) := by
  simp only [map_add, map_sub, map_mul, map_pow, double, triple, expand_X, ← expand_mul, ← pow_mul,
    show 2 * 2 = 4 by decide]

private theorem double_product_split : double ((u 1 * u 2 : Rˣ) : R) =
    triple (double (productA : R)) - X ^ 2 * triple (double (productB : R)) +
      X ^ 4 * triple (double (productC : R)) := by
  rw [product_split]
  exact double_dissection _ _ _

private theorem slice_zero_one : slice 0 (slice 1 pendSeries) =
    ((u 6 ^ 5 / (u 1 * u 2 * u 12 ^ 2) : Rˣ) : R) := by
  let k : Rˣ := u 6 / (u 1 * u 4)
  have ht : Units.map double.toMonoidHom (u 1 * u 2) = u 2 * u 4 := by
    simp only [double, map_mul, ← u_expand 2 1 (by decide) (by decide),
      ← u_expand 2 2 (by decide) (by decide)]
  have htv : double ((u 1 * u 2 : Rˣ) : R) = ((u 2 * u 4 : Rˣ) : R) := by
    simpa [Units.coe_map] using congrArg Units.val ht
  have hk : Units.map triple.toMonoidHom k = u 18 / (u 3 * u 12) := by
    simp only [k, triple, map_mul, map_div, ← u_expand 3 6 (by decide) (by decide),
      ← u_expand 3 1 (by decide) (by decide), ← u_expand 3 4 (by decide) (by decide)]
  have hkv : triple (k : R) = ((u 18 / (u 3 * u 12) : Rˣ) : R) := by
    simpa [Units.coe_map] using congrArg Units.val hk
  have hp : slice 1 pendSeries = double ((u 1 * u 2 : Rˣ) : R) * triple (k : R) := by
    rw [slice_one, htv, hkv, ← Units.val_mul]
    exact congrArg Units.val (show u 2 * u 4 * u 18 / (u 3 * u 12) =
      (u 2 * u 4) * (u 18 / (u 3 * u 12)) by simp only [div_eq_mul_inv, mul_assoc])
  have hd := double_product_split
  let a : R := double (productA : R) * (k : R)
  let b : R := double (productB : R) * (k : R)
  let c : R := double (productC : R) * (k : R)
  have hseries : slice 1 pendSeries = triple a - X ^ 2 * triple b + X * triple (X * c) := by
    rw [hp, hd]
    simp only [a, b, c, map_mul, triple, expand_X]
    ring
  have hs : slice 0 (slice 1 pendSeries) = a := by
    rw [hseries]
    simp only [map_add, map_sub]
    rw [slice_triple 0 a (by decide), slice_shift 0 2 b (by decide) (by decide),
      slice_X 0 (X * c) (by decide)]
    simp
  have hA : Units.map double.toMonoidHom productA = u 4 * u 6 ^ 4 / (u 2 * u 12 ^ 2) := by
    simp only [productA, double, map_mul, map_pow, map_div,
      ← u_expand 2 2 (by decide) (by decide), ← u_expand 2 3 (by decide) (by decide),
      ← u_expand 2 1 (by decide) (by decide), ← u_expand 2 6 (by decide) (by decide)]
  have hAv : double (productA : R) = ((u 4 * u 6 ^ 4 / (u 2 * u 12 ^ 2) : Rˣ) : R) := by
    simpa [Units.coe_map] using congrArg Units.val hA
  have hg : (u 4 * u 6 ^ 4 / (u 2 * u 12 ^ 2)) * k = u 6 ^ 5 / (u 1 * u 2 * u 12 ^ 2) := by
    simp [k, div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  rw [hs]
  change double (productA : R) * (k : R) = _
  rw [hAv, ← Units.val_mul, hg]

/-- **Three-dissection of the PEND series at $9n+1$.** For $d\in\{3,9\}$, let $P_d(q)$ be
the power series over $\mathbb{Z}/3\mathbb{Z}$ whose coefficient of $q^n$, for each integer
$n\ge 0$, counts partitions of $dn+1$ with no even part occurring exactly once, modulo three.
Then $P_9(q)=A(q^3)+q P_3(q^3)$ for some power series $A(q)$ over the same ring. -/
public theorem pendCount_nine_mul_add_one_dissection :
    ∃ a : R, (mk fun n => (pendCount (9 * n + 1) : ZMod 3)) =
      expand 3 (by decide) a +
        X * expand 3 (by decide) (mk fun n => (pendCount (3 * n + 1) : ZMod 3)) := by
  let k : Rˣ := u 2 ^ 4 / u 4 ^ 2
  have split : slice 0 (slice 1 pendSeries) = triple (k : R) * (psi : R) := by
    have hc : triple (k : R) = (k : R) ^ 3 := by
      simpa only [triple, ZMod.card] using FiniteField.PowerSeries.expand_card (k : R)
    rw [slice_zero_one, hc, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    apply congrArg Units.val
    dsimp only [k, psi]
    rw [← u_cube 2 (by decide), ← u_cube 4 (by decide)]
    apply Additive.ofMul.injective
    simp only [div_eq_mul_inv, ofMul_mul, ofMul_pow, ofMul_inv]; abel
  have ret : (k : R) * (psiB : R) = slice 1 pendSeries := by
    rw [slice_one, ← Units.val_mul]
    apply congrArg Units.val
    dsimp only [k, psiB]
    rw [← u_cube 6 (by decide), ← u_cube 4 (by decide), ← u_cube 2 (by decide)]
    apply Additive.ofMul.injective
    simp only [div_eq_mul_inv, ofMul_mul, ofMul_pow, ofMul_inv]; abel
  have h3 : (mk fun n => (pendCount (3 * n + 1) : ZMod 3)) = slice 1 pendSeries := by
    ext n
    simp [coeff_slice, pendSeries]
  have h9 : (mk fun n => (pendCount (9 * n + 1) : ZMod 3)) = slice 0 (slice 1 pendSeries) := by
    ext n
    simp [coeff_slice, pendSeries, show 3 * (3 * n) + 1 = 9 * n + 1 by omega]
  refine ⟨(k : R) * (psiA : R), ?_⟩
  rw [h9, h3, split, psi_split, ← ret]
  simp only [triple, map_mul]
  ring

@[expose] public section

/-- **3-dissection of $f_1 f_2$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the Euler
products in $\mathbb{Z}[[q]]$. Then
$f_1 f_2 f_3 f_6 f_9^2 f_{18}^2 = f_6^2 f_9^6 - q f_3 f_6 f_9^3 f_{18}^3 -
2 q^2 f_3^2 f_{18}^6$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 8. -/
public theorem f1_f2_dissection :
    qEulerProduct 1 * qEulerProduct 2 * qEulerProduct 3 * qEulerProduct 6 * qEulerProduct 9 ^ 2 *
        qEulerProduct 18 ^ 2 =
      qEulerProduct 6 ^ 2 * qEulerProduct 9 ^ 6
      - X * qEulerProduct 3 * qEulerProduct 6 * qEulerProduct 9 ^ 3 * qEulerProduct 18 ^ 3
      - 2 * X ^ 2 * qEulerProduct 3 ^ 2 * qEulerProduct 18 ^ 6 :=
  formal_dissections.2

/-- **Congruence modulo 3 for PEND partitions of 27n + 19.** Let $\mathrm{pend}(m)$ be the
number of PEND partitions of $m$. For every natural number $n$,
$\mathrm{pend}(27n + 19) \equiv 0 \pmod{3}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 2. -/
public theorem pendCount_twentySeven_mul_add_nineteen (n : ℕ) :
    pendCount (27 * n + 19) ≡ 0 [MOD 3] := by
  obtain ⟨a, ha⟩ := pendCount_nine_mul_add_one_dissection
  have h := congrArg (coeff (3 * n + 2)) ha
  rw [coeff_mk, map_add, coeff_expand_of_not_dvd _ _ a (by omega), ← pow_one X,
    coeff_X_pow_mul _ 1 (3 * n + 1), coeff_expand_of_not_dvd _ _ _ (by omega), add_zero] at h
  apply (ZMod.natCast_eq_natCast_iff _ _ 3).mp
  simpa only [show 9 * (3 * n + 2) + 1 = 27 * n + 19 by omega, Nat.cast_zero] using h

end

end MetaMathlibExt
