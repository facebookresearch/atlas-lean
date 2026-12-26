/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import MathlibExt.NumberTheory.NineRegularPartitionIteration

/-!
# 9-regular partitions modulo three and the divisor sum

For positive `n`, `card_nine_regular_modEq_sigma` identifies the number of 9-regular
partitions of `n` with the divisor sum at `3 * n + 1`, modulo three.
Ramanujan's Eisenstein derivative identities and the discriminant identity reduce the
integer tau series modulo three to the second weighted derivative of the divisor-sum
series. The public tau congruence then supplies the 9-regular partition count.

## References

S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions,
a Generalized Tau Function, and Partition Function Weighted Composition Sums*,
INTEGERS 24 (2024), Article A39 (arXiv:2509.26559).
-/

namespace MetaMathlibExt

open PowerSeries UpperHalfPlane
open scoped Topology Manifold

private noncomputable def theta {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  X * derivative f
private theorem coeff_theta {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    coeff n (theta f) = (n : R) * coeff n f := by
  cases n with
  | zero => simp [theta]
  | succ n => rw [theta, coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]; ring
private theorem cusp_deriv_qParam (f : ℍ → ℂ)
    (hp : Function.Periodic (f ∘ ofComplex) 1)
    (hh : MDiff f) (hb : IsBoundedAtImInfty f) (z : ℍ) :
    Derivative.normalizedDerivOfComplex f z =
      Function.Periodic.qParam 1 z * deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 z) := by
  have hF := differentiableAt_cuspFunction (by norm_num : (0 : ℝ) < 1) hp hh hb
    (Function.Periodic.norm_qParam_lt_one (h := 1) (by norm_num) z.im_pos)
  have hq : HasDerivAt (Function.Periodic.qParam 1)
      (Function.Periodic.qParam 1 z * (2 * Real.pi * Complex.I)) (z : ℂ) := by
    have hfun : Function.Periodic.qParam 1 =
        fun w : ℂ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w) := by
      funext w
      simp [Function.Periodic.qParam]
    rw [hfun]
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (z : ℂ)).const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  have heq : cuspFunction 1 f ∘ Function.Periodic.qParam 1 = f ∘ ofComplex :=
    funext fun w => Function.Periodic.eq_cuspFunction (by norm_num) hp w
  have hc := hF.hasDerivAt.comp (z : ℂ) hq
  rw [heq] at hc
  rw [Derivative.normalizedDerivOfComplex, hc.deriv]
  field_simp [Complex.two_pi_I_ne_zero]
private theorem cusp_deriv_near_zero (f : ℍ → ℂ)
    (hp : Function.Periodic (f ∘ ofComplex) 1)
    (hh : MDiff f) (hb : IsBoundedAtImInfty f) :
    cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝 (0 : ℂ)]
      fun q => q * deriv (cuspFunction 1 f) q := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with q hq
  have hnorm : ‖q‖ < 1 := by simpa using hq
  by_cases hzero : q = 0
  · subst q
    simp only [zero_mul]
    exact Function.Periodic.cuspFunction_zero_of_zero_at_inf (by norm_num)
      ((Derivative.isZeroAtImInfty_normalizedDerivOfComplex hh hb).comp
        tendsto_comap_im_ofComplex)
  · let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hnorm hzero⟩
    have hz : Function.Periodic.qParam 1 z = q :=
      Function.Periodic.qParam_right_inv (by norm_num) hzero
    have hzpos : 0 < (Function.Periodic.invQParam 1 q).im := z.im_pos
    have hzof : ofComplex (Function.Periodic.invQParam 1 q) = z := by
      apply UpperHalfPlane.ext
      simp only [ofComplex_apply_of_im_pos hzpos]
      rfl
    have h := cusp_deriv_qParam f hp hh hb z
    rw [hz] at h
    simpa only [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hzero,
      Function.comp_apply, hzof] using h
private theorem qExpansion_deriv (f : ℍ → ℂ)
    (hp : Function.Periodic (f ∘ ofComplex) 1)
    (hh : MDiff f) (hb : IsBoundedAtImInfty f) :
    qExpansion 1 (Derivative.normalizedDerivOfComplex f) = theta (qExpansion 1 f) := by
  have hF : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    analyticAt_cuspFunction_zero (by norm_num) hp hh hb
  ext n
  rw [coeff_theta, qExpansion_coeff, qExpansion_coeff]
  have heq := cusp_deriv_near_zero f hp hh hb
  have hid : iteratedDeriv n (fun q : ℂ => q * deriv (cuspFunction 1 f) q) 0 =
      (n : ℂ) * iteratedDeriv n (cuspFunction 1 f) 0 := by
    cases n with
    | zero => simp
    | succ n =>
      change iteratedDeriv (n + 1) (fun q => id q * deriv (cuspFunction 1 f) q) 0 = _
      rw [iteratedDeriv_fun_mul (contDiffAt_id.of_le le_top)
        (hF.deriv.contDiffAt.of_le le_top)]
      have hidzero (i : ℕ) : iteratedDeriv i (id : ℂ → ℂ) 0 =
          if i = 1 then 1 else 0 := by
        have hId : (id : ℂ → ℂ) = fun a => a := rfl
        rw [hId]
        exact iteratedDeriv_fun_id_zero
      simp_rw [hidzero, mul_ite, ite_mul, mul_zero, mul_one]
      simp [← iteratedDeriv_succ']
  rw [heq.iteratedDeriv_eq n, hid]
  ring
private noncomputable def sigmaSeries (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma k n : ℤ)
private theorem qExpansion_E2 :
    qExpansion 1 EisensteinSeries.E2 = 1 - 24 * (sigmaSeries 1).map (Int.castRingHom ℂ) := by
  have ha : AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
    analyticAt_cuspFunction_zero (by norm_num) EisensteinSeries.E2_periodic
      E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2
  ext n
  let F : C(ℍ, ℂ) := ⟨EisensteinSeries.E2, E2_mdifferentiable.continuous⟩
  have hF : (F : ℍ → ℂ) = EisensteinSeries.E2 := rfl
  have hs (z : ℍ) : HasSum (fun m : ℕ =>
      (if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℂ)) •
        Function.Periodic.qParam 1 z ^ m) (F z) := by
    rw [hF]
    simpa only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
      using EisensteinSeries.hasSum_qExpansion_E2 z
  have h := qExpansion_coeff_unique (f := F) (by norm_num) ha hs n
  rw [hF] at h
  rw [← h, map_sub, coeff_ofNat_mul, coeff_map, sigmaSeries, coeff_mk]
  cases n with
  | zero => simp
  | succ n => simp
private theorem qExpansion_E4 :
    qExpansion 1 ModularForm.E₄ = 1 + 240 * (sigmaSeries 3).map (Int.castRingHom ℂ) := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff _ (by decide), map_add, coeff_ofNat_mul,
    coeff_map, sigmaSeries, coeff_mk]
  cases n with
  | zero => simp
  | succ n => norm_num [bernoulli]
private theorem qExpansion_E6 :
    qExpansion 1 ModularForm.E₆ = 1 - 504 * (sigmaSeries 5).map (Int.castRingHom ℂ) := by
  have h6 : bernoulli 6 = 1 / 42 := by decide +kernel
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff _ (by decide), map_sub, coeff_ofNat_mul,
    coeff_map, sigmaSeries, coeff_mk]
  cases n with
  | zero => simp
  | succ n => norm_num [h6]
private theorem theta_add {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    theta (f + g) = theta f + theta g := by simp [theta, mul_add]
private theorem theta_sub {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    theta (f - g) = theta f - theta g := by simp [theta, mul_sub]
private theorem theta_one {R : Type*} [CommRing R] : theta (1 : R⟦X⟧) = 0 := by
  simp [theta]
private theorem theta_nat {R : Type*} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    theta ((n : R⟦X⟧) * f) = n * theta f := by
  simp only [theta, Derivation.leibniz, Derivation.map_natCast]
  ring
private theorem theta_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : R⟦X⟧) : (theta f).map φ = theta (f.map φ) := by
  ext n
  simp only [coeff_map, coeff_theta, map_mul, map_natCast]
private theorem eisenstein_derivative_identities :
    6 * theta (sigmaSeries 1) = sigmaSeries 1 - 12 * sigmaSeries 1 ^ 2 + 5 * sigmaSeries 3 ∧
    30 * theta (sigmaSeries 3) = 10 * sigmaSeries 3 - sigmaSeries 1 -
      240 * sigmaSeries 1 * sigmaSeries 3 + 21 * sigmaSeries 5 := by
  let φ := Int.castRingHom ℂ
  let A := (sigmaSeries 1).map φ
  let B := (sigmaSeries 3).map φ
  let C := (sigmaSeries 5).map φ
  have ha2 : AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
    analyticAt_cuspFunction_zero (by norm_num) EisensteinSeries.E2_periodic
      E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2
  have ha4 := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL
  have ha6 := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆
    (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL
  have hasq : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 ^ 2)) 0 := by
    rw [pow_two, cuspFunction_mul ha2.continuousAt ha2.continuousAt]
    exact ha2.mul ha2
  have hasub : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 ^ 2 - ModularForm.E₄)) 0 := by
    rw [cuspFunction_sub hasq.continuousAt ha4.continuousAt]
    exact hasq.sub ha4
  have h2 := congrArg (qExpansion 1) Derivative.normalizedDerivOfComplex_E₂
  rw [qExpansion_deriv _ EisensteinSeries.E2_periodic E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2, qExpansion_smul hasub,
    qExpansion_sub hasq ha4, pow_two, qExpansion_mul ha2 ha2,
    qExpansion_E2, qExpansion_E4, theta_sub, theta_one] at h2
  have ht24 : theta (24 * A) = 24 * theta A := by
    simpa only [Nat.cast_ofNat] using theta_nat 24 A
  rw [ht24] at h2
  have h2' := congrArg (fun f : ℂ⟦X⟧ => (12 : ℂ) • f) h2
  simp only [smul_smul] at h2'
  norm_num only at h2'
  simp only [one_smul, smul_eq_C_mul, map_ofNat] at h2'
  have H2 : 6 * theta A = A - 12 * A ^ 2 + 5 * B := by
    apply mul_left_cancel₀ (show (48 : ℂ⟦X⟧) ≠ 0 by
      intro h
      have := congrArg (coeff 0) h
      norm_num [map_ofNat] at this)
    linear_combination -h2'
  have hamul : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 * ModularForm.E₄)) 0 := by
    rw [cuspFunction_mul ha2.continuousAt ha4.continuousAt]
    exact ha2.mul ha4
  have hasub' : AnalyticAt ℂ (cuspFunction 1
      (EisensteinSeries.E2 * ModularForm.E₄ - ModularForm.E₆)) 0 := by
    rw [cuspFunction_sub hamul.continuousAt ha6.continuousAt]
    exact hamul.sub ha6
  have h4 := congrArg (qExpansion 1) Derivative.normalizedDerivOfComplex_E₄
  rw [qExpansion_deriv _ (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
    one_mem_strictPeriods_SL) ModularForm.E₄.holo'
    (ModularFormClass.bdd_at_infty ModularForm.E₄), qExpansion_smul hasub',
    qExpansion_sub hamul ha6, qExpansion_mul ha2 ha4,
    qExpansion_E2, qExpansion_E4, qExpansion_E6] at h4
  rw [theta_add, theta_one] at h4
  have ht240 : theta (240 * B) = 240 * theta B := by
    simpa only [Nat.cast_ofNat] using theta_nat 240 B
  rw [ht240] at h4
  have h4' := congrArg (fun f : ℂ⟦X⟧ => (3 : ℂ) • f) h4
  simp only [smul_smul] at h4'
  norm_num only at h4'
  simp only [one_smul, smul_eq_C_mul, map_ofNat] at h4'
  have H4 : 30 * theta B = 10 * B - A - 240 * A * B + 21 * C := by
    apply mul_left_cancel₀ (show (24 : ℂ⟦X⟧) ≠ 0 by
      intro h
      have := congrArg (coeff 0) h
      norm_num [map_ofNat] at this)
    linear_combination h4'
  constructor
  · apply (PowerSeries.map_injective φ Int.cast_injective)
    simpa only [map_mul, map_sub, map_add, map_pow, map_ofNat, theta_map] using H2
  · apply (PowerSeries.map_injective φ Int.cast_injective)
    simpa only [map_mul, map_sub, map_add, map_pow, map_ofNat, theta_map] using H4
private theorem discriminant_series_identity :
    12 * (X * pentagonalSeries ℤ ^ 24) = 5 * sigmaSeries 3 + 7 * sigmaSeries 5 +
      1200 * sigmaSeries 3 ^ 2 + 96000 * sigmaSeries 3 ^ 3 - 1764 * sigmaSeries 5 ^ 2 := by
  let E := pentagonalSeries ℂ
  let q (z : ℍ) := Function.Periodic.qParam 1 z
  let f (z : ℍ) := eulerFunction (q z)
  have hE (z : ℍ) : HasSum (fun n => coeff n E * q z ^ n) (f z) :=
    hasSum_eulerFunction_pentagonalSeries
      (Function.Periodic.norm_qParam_lt_one (h := 1) (by norm_num) z.im_pos)
  have h2 (z : ℍ) : HasSum (fun n => coeff n (E ^ 2) * q z ^ n) (f z ^ 2) := by
    simpa only [pow_two] using ModularCurve.hasSum_qParam_mul 1 (by norm_num) E E f f hE hE z
  have h4 (z : ℍ) : HasSum (fun n => coeff n (E ^ 4) * q z ^ n) (f z ^ 4) := by
    simpa only [pow_add E 2 2, pow_add (f z) 2 2] using
      ModularCurve.hasSum_qParam_mul 1 (by norm_num) _ _ _ _ h2 h2 z
  have h8 (z : ℍ) : HasSum (fun n => coeff n (E ^ 8) * q z ^ n) (f z ^ 8) := by
    simpa only [pow_add E 4 4, pow_add (f z) 4 4] using
      ModularCurve.hasSum_qParam_mul 1 (by norm_num) _ _ _ _ h4 h4 z
  have h16 (z : ℍ) : HasSum (fun n => coeff n (E ^ 16) * q z ^ n) (f z ^ 16) := by
    simpa only [pow_add E 8 8, pow_add (f z) 8 8] using
      ModularCurve.hasSum_qParam_mul 1 (by norm_num) _ _ _ _ h8 h8 z
  have h24 (z : ℍ) : HasSum (fun n => coeff n (E ^ 24) * q z ^ n) (f z ^ 24) := by
    simpa only [pow_add E 16 8, pow_add (f z) 16 8] using
      ModularCurve.hasSum_qParam_mul 1 (by norm_num) _ _ _ _ h16 h8 z
  have hX (z : ℍ) : HasSum (fun n => coeff n (X : ℂ⟦X⟧) * q z ^ n) (q z) := by
    simpa +contextual [coeff_X] using (hasSum_ite_eq (1 : ℕ) (q z))
  have hT (z : ℍ) : HasSum (fun n => coeff n (X * E ^ 24) * q z ^ n)
      (ModularForm.discriminant z) := by
    have h := ModularCurve.hasSum_qParam_mul 1 (by norm_num) _ _ _ _ hX h24 z
    have hprod := (hasProd_eulerFunction
      (Function.Periodic.norm_qParam_lt_one (h := 1) (by norm_num) z.im_pos)).pow 24
    simpa only [ModularForm.discriminant_eq_q_prod, hprod.tprod_eq] using h
  let G := (1728 : ℂ) • CuspForm.discriminant
  have hG : (G : ℍ → ℂ) = (ModularForm.E₄ : ℍ → ℂ) ^ 3 -
      (ModularForm.E₆ : ℍ → ℂ) ^ 2 := by
    funext z
    change (1728 : ℂ) * ModularForm.discriminant z =
      ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2
    linear_combination 1728 * ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
  have hcoeff (n : ℕ) : coeff n (1728 * (X * E ^ 24)) = coeff n (qExpansion 1 G) := by
    refine ModularFormClass.qExpansion_coeff_unique (f := G)
      (c := fun m => coeff m (1728 * (X * E ^ 24))) (by norm_num)
      one_mem_strictPeriods_SL ?_ n
    intro z
    change HasSum _ ((1728 : ℂ) * ModularForm.discriminant z)
    simpa only [coeff_ofNat_mul, smul_eq_mul, mul_assoc, q] using (hT z).mul_left (1728 : ℂ)
  have hser : 1728 * (X * E ^ 24) = qExpansion 1 G := PowerSeries.ext hcoeff
  rw [hG] at hser
  have ha4 := ModularFormClass.analyticAt_cuspFunction_zero (ModularForm.E₄.pow 3)
    (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL
  have ha6 := ModularFormClass.analyticAt_cuspFunction_zero (ModularForm.E₆.pow 2)
    (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL
  rw [ModularForm.coe_pow] at ha4 ha6
  have hpow4 : qExpansion 1 ((ModularForm.E₄ : ℍ → ℂ) ^ 3) =
      qExpansion 1 ModularForm.E₄ ^ 3 := by
    rw [← ModularForm.coe_pow, ModularForm.qExpansion_pow (by norm_num) one_mem_strictPeriods_SL]
  have hpow6 : qExpansion 1 ((ModularForm.E₆ : ℍ → ℂ) ^ 2) =
      qExpansion 1 ModularForm.E₆ ^ 2 := by
    rw [← ModularForm.coe_pow, ModularForm.qExpansion_pow (by norm_num) one_mem_strictPeriods_SL]
  rw [qExpansion_sub ha4 ha6, hpow4, hpow6, qExpansion_E4, qExpansion_E6] at hser
  have HC : 12 * (X * E ^ 24) = 5 * (sigmaSeries 3).map (Int.castRingHom ℂ) +
      7 * (sigmaSeries 5).map (Int.castRingHom ℂ) +
      1200 * (sigmaSeries 3).map (Int.castRingHom ℂ) ^ 2 +
      96000 * (sigmaSeries 3).map (Int.castRingHom ℂ) ^ 3 -
      1764 * (sigmaSeries 5).map (Int.castRingHom ℂ) ^ 2 := by
    apply mul_left_cancel₀ (show (144 : ℂ⟦X⟧) ≠ 0 by
      intro h
      have := congrArg (coeff 0) h
      norm_num [map_ofNat] at this)
    linear_combination hser
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  have hmap : (pentagonalSeries ℤ).map (Int.castRingHom ℂ) = pentagonalSeries ℂ := by
    ext n
    obtain ⟨s, hsZ, hsC⟩ := ((coeff_prod_one_sub_X_pow_eventually_eq ℤ n).and
      (coeff_prod_one_sub_X_pow_eventually_eq ℂ n)).exists
    rw [coeff_map, ← hsZ, ← hsC, ← coeff_map]
    congr 1
    simp
  simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_X, hmap] using HC
private theorem sigma_three_sub_dvd (n : ℕ) :
    (3 : ℤ) ∣ (ArithmeticFunction.sigma 3 n : ℤ) - (ArithmeticFunction.sigma 1 n : ℤ) := by
  have h : (ArithmeticFunction.sigma 3 n : ZMod 3) =
      (ArithmeticFunction.sigma 1 n : ZMod 3) := by
    simp [ArithmeticFunction.sigma_apply, ZMod.pow_card]
  apply Int.modEq_zero_iff_dvd.mp
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  simpa using sub_eq_zero.mpr h
private theorem sigma_series_lift :
    ∃ K : ℤ⟦X⟧, sigmaSeries 3 = sigmaSeries 1 + 3 * K := by
  refine ⟨PowerSeries.mk (fun n =>
    ((ArithmeticFunction.sigma 3 n : ℤ) - (ArithmeticFunction.sigma 1 n : ℤ)) / 3), ?_⟩
  ext n
  rw [map_add, coeff_ofNat_mul, coeff_mk]
  simp only [sigmaSeries, coeff_mk]
  have hd := Int.ediv_mul_cancel (sigma_three_sub_dvd n)
  linear_combination -hd
private theorem integral_series_identities (K : ℤ⟦X⟧)
    (hB : sigmaSeries 3 = sigmaSeries 1 + 3 * K) :
    5 * K = 2 * theta (sigmaSeries 1) - 2 * sigmaSeries 1 +
      4 * sigmaSeries 1 ^ 2 ∧
    4 * (X * pentagonalSeries ℤ ^ 24) =
      4 * theta (sigmaSeries 1) + 28 * sigmaSeries 1 ^ 2 + 10 * theta K +
      80 * sigmaSeries 1 * K + 400 * sigmaSeries 3 ^ 2 +
      32000 * sigmaSeries 3 ^ 3 - 588 * sigmaSeries 5 ^ 2 := by
  obtain ⟨h2, h4⟩ := eisenstein_derivative_identities
  have hT := discriminant_series_identity
  have hthree : (3 : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    norm_num [map_ofNat] at this
  have hK : 5 * K = 2 * theta (sigmaSeries 1) -
      2 * sigmaSeries 1 + 4 * sigmaSeries 1 ^ 2 := by
    apply mul_left_cancel₀ hthree
    linear_combination -h2 - 5 * hB
  have hAlt : 12 * (X * pentagonalSeries ℤ ^ 24) =
      2 * theta (sigmaSeries 1) + 4 * sigmaSeries 1 ^ 2 + 10 * theta (sigmaSeries 3) +
      80 * sigmaSeries 1 * sigmaSeries 3 + 1200 * sigmaSeries 3 ^ 2 +
      96000 * sigmaSeries 3 ^ 3 - 1764 * sigmaSeries 5 ^ 2 := by
    apply mul_left_cancel₀ hthree
    linear_combination 3 * hT - h4 - h2
  have hDB := congrArg theta hB
  rw [theta_add] at hDB
  have ht3 : theta (3 * K) = 3 * theta K := by
    simpa only [Nat.cast_ofNat] using theta_nat 3 K
  rw [ht3] at hDB
  refine ⟨hK, ?_⟩
  apply mul_left_cancel₀ hthree
  linear_combination hAlt + 10 * hDB + 80 * sigmaSeries 1 * hB

private theorem algebra_mod_three (A B C K T : (ZMod 3)⟦X⟧)
    (hB : B = A)
    (hK : 5 * K = 2 * theta A - 2 * A + 4 * A ^ 2)
    (hT : 4 * T = 4 * theta A + 28 * A ^ 2 + 10 * theta K + 80 * A * K +
      400 * B ^ 2 + 32000 * B ^ 3 - 588 * C ^ 2) :
    T = theta (theta A) := by
  have hthree : (3 : (ZMod 3)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (PowerSeries.C (R := ZMod 3)) (show (3 : ZMod 3) = 0 by decide)
  have hK' : K = theta A - A + 2 * A ^ 2 := by
    linear_combination 2 * hK + (-3 * K + theta A - A + 2 * A ^ 2) * hthree
  have hDK : theta K = theta (theta A) - theta A + 4 * A * theta A := by
    have htwo : derivative (2 : (ZMod 3)⟦X⟧) = 0 :=
      Derivation.map_natCast _ 2
    rw [hK']
    simp only [theta, map_add, map_sub, pow_two, Derivation.leibniz,
      htwo, derivative_X]
    ring
  rw [hB, hDK, hK'] at hT
  linear_combination hT + (-T + 3 * theta (theta A) - 2 * theta A +
    116 * A ^ 2 + 40 * A * theta A + 10720 * A ^ 3 - 196 * C ^ 2) * hthree
private theorem tau_series_mod_three :
    (X * pentagonalSeries ℤ ^ 24).map (Int.castRingHom (ZMod 3)) =
      theta (theta ((sigmaSeries 1).map (Int.castRingHom (ZMod 3)))) := by
  let φ := Int.castRingHom (ZMod 3)
  obtain ⟨K, hB⟩ := sigma_series_lift
  obtain ⟨hK, hT⟩ := integral_series_identities K hB
  have hthree : (3 : (ZMod 3)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (PowerSeries.C (R := ZMod 3)) (show (3 : ZMod 3) = 0 by decide)
  apply algebra_mod_three ((sigmaSeries 1).map φ) ((sigmaSeries 3).map φ)
    ((sigmaSeries 5).map φ) (K.map φ)
  · simpa only [map_add, map_mul, map_ofNat, hthree, zero_mul, add_zero] using
      congrArg (PowerSeries.map φ) hB
  · simpa only [map_add, map_sub, map_mul, map_ofNat, map_pow, theta_map] using
      congrArg (PowerSeries.map φ) hK
  · simpa only [map_add, map_sub, map_mul, map_ofNat, map_pow, map_X, theta_map] using
      congrArg (PowerSeries.map φ) hT

@[expose] public section

/-- **9-regular partitions modulo 3 and the divisor sum.** Let $R_9(m)$ denote the number of
partitions of $m$ in which no part is divisible by $9$, and let $\sigma(m)$ be the sum of the
positive divisors of $m$. For every positive integer $n$, $R_9(n) \equiv \sigma(3n + 1) \pmod 3$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Corollary 2 (`integers-2024-A39-cor-2`). -/
public theorem card_nine_regular_modEq_sigma (n : ℕ) (hn : 0 < n) :
    ((Nat.Partition.restricted (n) (¬ 9 ∣ ·)).card : ℤ)
        ≡ (ArithmeticFunction.sigma 1 (3 * n + 1) : ℤ) [ZMOD 3] := by
  have hτ : generalizedTau 24 (3 * n + 1) ≡
      (ArithmeticFunction.sigma 1 (3 * n + 1) : ℤ) [ZMOD 3] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
    rw [show (24 : ℤ) = ((24 : ℕ) : ℤ) from rfl, generalizedTau_natCast]
    change Int.castRingHom (ZMod 3) (coeff (3 * n + 1) (X * pentagonalSeries ℤ ^ 24)) = _
    rw [← coeff_map, tau_series_mod_three, coeff_theta, coeff_theta]
    simp [sigmaSeries, coeff_map, Nat.cast_add, Nat.cast_mul,
      show (3 : ZMod 3) = 0 by decide]
  have h := ramanujanTau_succ_modEq_nine_regular (3 * n) (by omega)
  have hd : 3 ∣ 3 * n := dvd_mul_right 3 n
  have hR : generalizedTau 24 (3 * n + 1) ≡
      ((Nat.Partition.restricted n (¬ 9 ∣ ·)).card : ℤ) [ZMOD 3] := by
    have hdiv : 3 * n / 3 = n := by omega
    rw [ite_eq_left hd] at h
    rw [hdiv] at h
    exact h
  exact hR.symm.trans hτ

end

end MetaMathlibExt
