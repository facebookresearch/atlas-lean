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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionCardPrimeRegularModEqGeneralizedTauPred

/-!
# 25-regular partitions modulo 5 and the divisor sum

For each positive natural number `n`, the number of 25-regular partitions of `n`
is congruent modulo 5 to `(n + 1) * ArithmeticFunction.sigma 1 (n + 1)`.
The proof combines the existing partition-to-tau congruence with coefficient comparisons
in the Eisenstein-series identities for the discriminant and the derivative of `E₂`.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39 (arXiv:2509.26559), Corollary 3.
-/

open Complex EisensteinSeries Filter Finset ModularForm PowerSeries
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma Derivative Real Topology Manifold MatrixGroups

namespace MetaMathlibExt

private theorem coeff_normalizedDeriv (f : ℍ → ℂ) (hf : MDiff f)
    (hp : Function.Periodic (f ∘ ofComplex) 1) (hb : IsBoundedAtImInfty f)
    (hD : ContinuousAt (cuspFunction 1 (D f)) 0) (n : ℕ) :
    coeff n (qExpansion 1 (D f)) = n * coeff n (qExpansion 1 f) := by
  have hF : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    analyticAt_cuspFunction_zero one_pos hp hf hb
  let g (q : ℂ) := q * deriv (cuspFunction 1 f) q
  have heq (q : ℂ) (hq : ‖q‖ < 1) (hne : q ≠ 0) : cuspFunction 1 (D f) q = g q := by
    let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hne⟩
    have hqτ : Function.Periodic.qParam 1 τ = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hne
    have hcomp : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)]
        cuspFunction 1 f ∘ Function.Periodic.qParam 1 := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      simpa only [Function.comp_apply, ofComplex_apply_of_im_pos hz] using
        (eq_cuspFunction (f := f) ⟨z, hz⟩ one_ne_zero hp).symm
    have hparam : Function.Periodic.qParam 1 = fun z : ℂ ↦ exp (2 * π * I * z) := by
      funext z
      simp [Function.Periodic.qParam]
    have hqDeriv : HasDerivAt (Function.Periodic.qParam 1) (q * (2 * π * I)) (τ : ℂ) := by
      rw [← hqτ, hparam]
      simpa only [mul_one, id_eq] using ((hasDerivAt_id (τ : ℂ)).const_mul (2 * π * I)).cexp
    have hdF := (differentiableAt_cuspFunction one_pos hp hf hb hq).hasDerivAt
    rw [← hqτ] at hdF
    have hd := (hdF.comp (τ : ℂ) hqDeriv).deriv
    rw [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hne,
      Function.comp_apply, ofComplex_apply_of_im_pos τ.im_pos]
    change (D f) τ = g q
    rw [Derivative.normalizedDerivOfComplex, hcomp.deriv_eq, hd, hqτ]
    dsimp [g]
    field_simp [two_pi_I_ne_zero]
  have heq' : cuspFunction 1 (D f) =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hne hq
    exact heq q (by simpa only [Metric.mem_ball, dist_zero_right] using hq) (by simpa using hne)
  have hzero : cuspFunction 1 (D f) 0 = g 0 :=
    tendsto_nhds_unique (hD.continuousWithinAt.congr' heq')
      (continuousAt_id.mul hF.deriv.continuousAt).continuousWithinAt
  have heq'' : cuspFunction 1 (D f) =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    rcases eq_or_ne q 0 with rfl | hne
    · exact hzero
    · exact heq q (by simpa only [Metric.mem_ball, dist_zero_right] using hq) hne
  rw [qExpansion_coeff, heq''.iteratedDeriv_eq, qExpansion_coeff]
  cases n with
  | zero => simp [g]
  | succ n =>
    dsimp only [g]
    rw [iteratedDeriv_fun_mul (f := fun q : ℂ ↦ q) contDiffAt_id hF.deriv.contDiffAt,
      Finset.sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · have hid : iteratedDeriv 1 (fun q : ℂ ↦ q) 0 = 1 := by
        simp [iteratedDeriv_fun_id_zero]
      rw [Nat.choose_one_right, hid, mul_one, Nat.add_sub_cancel, iteratedDeriv_succ']
      ring
    · intro i _ hi
      simp [iteratedDeriv_fun_id_zero, hi]

private def divisorSeries (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (σ k n : ℤ)

private theorem qExpansion_E2 : qExpansion 1 E2 =
    (1 - 24 * divisorSeries 1).map (Int.castRingHom ℂ) := by
  let f : ContinuousMap ℍ ℂ := ⟨E2, E2_mdifferentiable.continuous⟩
  have hE : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
    analyticAt_cuspFunction_zero one_pos E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2
  ext i
  have hi := UpperHalfPlane.qExpansion_coeff_unique (f := f) one_pos hE
    (c := fun i ↦ if i = 0 then 1 else -24 * (σ 1 i : ℂ))
    (fun τ ↦ by
      simpa only [f, ContinuousMap.coe_mk, Function.Periodic.qParam, ofReal_one, div_one]
        using hasSum_qExpansion_E2 τ) i
  change (if i = 0 then 1 else -24 * (σ 1 i : ℂ)) = coeff i (qExpansion 1 E2) at hi
  rw [← hi]
  rw [coeff_map]
  by_cases hz : i = 0 <;> simp [hz, divisorSeries, coeff_one, coeff_ofNat_mul, neg_mul]

private theorem qExpansion_E4 : qExpansion 1 E₄ =
    (1 + 240 * divisorSeries 3).map (Int.castRingHom ℂ) := by
  ext n
  rw [coeff_map]
  by_cases hn : n = 0 <;>
    norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, divisorSeries, hn, coeff_one, coeff_ofNat_mul,
      show bernoulli 4 = -1 / 30 by decide +kernel]

private theorem qExpansion_E6 : qExpansion 1 E₆ =
    (1 - 504 * divisorSeries 5).map (Int.castRingHom ℂ) := by
  ext n
  rw [coeff_map]
  by_cases hn : n = 0 <;>
    norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, divisorSeries, hn, coeff_one, coeff_ofNat_mul,
      show bernoulli 6 = 1 / 42 by decide +kernel]

private theorem derivative_eisenstein_coeff (n : ℕ) :
    12 * (n : ℤ) * coeff n (1 - 24 * divisorSeries 1) =
      coeff n ((1 - 24 * divisorSeries 1) ^ 2 - (1 + 240 * divisorSeries 3)) := by
  have hE : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
    analyticAt_cuspFunction_zero one_pos E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2
  have h4 : AnalyticAt ℂ (cuspFunction 1 E₄) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hEE : AnalyticAt ℂ (cuspFunction 1 (E2 * E2)) 0 := by
    rw [cuspFunction_mul hE.continuousAt hE.continuousAt]
    exact hE.mul hE
  have hsub : AnalyticAt ℂ (cuspFunction 1 (E2 * E2 - E₄)) 0 := by
    rw [cuspFunction_sub hEE.continuousAt h4.continuousAt]
    exact hEE.sub h4
  have hRam : D E2 = (12⁻¹ : ℂ) • (E2 * E2 - E₄) := by
    simpa only [pow_two] using Derivative.normalizedDerivOfComplex_E₂
  have hD : ContinuousAt (cuspFunction 1 (D E2)) 0 := by
    rw [hRam, cuspFunction_smul hsub.continuousAt]
    exact hsub.continuousAt.const_smul _
  have hseries := congrArg (qExpansion 1) hRam
  rw [qExpansion_smul hsub, qExpansion_sub hEE h4, qExpansion_mul hE hE,
    qExpansion_E2, qExpansion_E4, ← map_mul, ← map_sub] at hseries
  have hc := congrArg (coeff n) hseries
  rw [coeff_normalizedDeriv E2 E2_mdifferentiable E2_periodic isBoundedAtImInfty_E2 hD,
    qExpansion_E2, coeff_smul, smul_eq_mul, coeff_map, coeff_map] at hc
  simp only [Int.coe_castRingHom] at hc
  have hr : (12 : ℂ) * n * ((coeff n (1 - 24 * divisorSeries 1) : ℤ) : ℂ) =
      ((coeff n ((1 - 24 * divisorSeries 1) ^ 2 - (1 + 240 * divisorSeries 3)) : ℤ) : ℂ) := by
    rw [pow_two]
    linear_combination 12 * hc
  exact_mod_cast hr

private theorem tau_eisenstein_coeff (n : ℕ) :
    1728 * generalizedTau 24 n =
      coeff n ((1 + 240 * divisorSeries 3) ^ 3 - (1 - 504 * divisorSeries 5) ^ 2) := by
  let F : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)
  have hF : qExpansion 1 F =
      (((1 + 240 * divisorSeries 3) ^ 3 - (1 - 504 * divisorSeries 5) ^ 2).map
        (Int.castRingHom ℂ)) := by
    simp only [F, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      qExpansion_E4, qExpansion_E6, map_sub, map_pow]
  have hmap : (pentagonalSeries ℤ).map (Int.castRingHom ℂ) = pentagonalSeries ℂ := by
    ext i
    by_cases hi : i ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hi
      simp [-Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hi]
  have he (a : ℕ) (z : ℍ) : HasSum
      (fun i ↦ coeff i (pentagonalSeries ℂ ^ a) * Function.Periodic.qParam 1 z ^ i)
      (eulerFunction (Function.Periodic.qParam 1 z) ^ a) := by
    induction a generalizing z with
    | zero => simpa +contextual [coeff_one] using (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
    | succ a ih =>
      simp only [pow_succ]
      exact ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _ ih
        (fun τ ↦ hasSum_eulerFunction_pentagonalSeries
          (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)) z
  have hx (z : ℍ) : HasSum
      (fun i ↦ coeff i (X : ℂ⟦X⟧) * Function.Periodic.qParam 1 z ^ i)
      (Function.Periodic.qParam 1 z) := by
    simpa +contextual [coeff_X] using
      (hasSum_ite_eq (1 : ℕ) (Function.Periodic.qParam 1 z))
  have hc := ModularFormClass.qExpansion_coeff_unique (f := F)
    (c := fun i ↦ (1728 : ℂ) * (generalizedTau 24 i : ℂ))
    one_pos one_mem_strictPeriods_SL (fun z ↦ by
      have hq := Function.Periodic.norm_qParam_lt_one (h := 1) one_pos z.im_pos
      have hprod := ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _ hx (he 24) z
      have hz : F z = 1728 * (Function.Periodic.qParam 1 z *
          eulerFunction (Function.Periodic.qParam 1 z) ^ 24) := by
        change E₄ z ^ 3 - E₆ z ^ 2 = _
        rw [← ((hasProd_eulerFunction hq).pow 24).tprod_eq, ← discriminant_eq_q_prod]
        linear_combination -1728 * discriminant_eq_E₄_cube_sub_E₆_sq z
      rw [hz]
      convert hprod.mul_left (1728 : ℂ) using 1
      ext i
      rw [show (24 : ℤ) = ((24 : ℕ) : ℤ) by rfl, generalizedTau_natCast]
      have hm := congrArg (coeff i) (show (X * pentagonalSeries ℤ ^ 24).map
        (Int.castRingHom ℂ) = X * pentagonalSeries ℂ ^ 24 by simp [hmap])
      simp only [coeff_map, Int.coe_castRingHom] at hm
      rw [hm]
      ring) n
  rw [hF, coeff_map] at hc
  simp only [Int.coe_castRingHom] at hc
  exact_mod_cast hc

private theorem divisorSeries_five_map :
    (divisorSeries 5).map (Int.castRingHom (ZMod 5)) =
      (divisorSeries 1).map (Int.castRingHom (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  ext n
  simp only [coeff_map, divisorSeries, coeff_mk, Int.coe_castRingHom, Int.cast_natCast]
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
  exact Finset.sum_congr rfl fun d _ ↦ by simp

private theorem tau_mod_five (n : ℕ) (hn : 0 < n) :
    generalizedTau 24 n ≡ (n : ℤ) * (σ 1 n : ℤ) [ZMOD 5] := by
  let φ := PowerSeries.map (Int.castRingHom (ZMod 5))
  let S := φ (divisorSeries 1)
  have h2 : φ (1 - 24 * divisorSeries 1) = 1 + S := by
    simp only [φ, map_sub, map_one, map_mul]
    have h : (24 : (ZMod 5)⟦X⟧) = -1 := by
      rw [← map_ofNat C, show (24 : ZMod 5) = -1 by decide, map_neg, map_one]
    rw [map_ofNat, h]
    simp [S, φ]
  have h4 : φ (1 + 240 * divisorSeries 3) = 1 := by
    simp only [φ, map_add, map_one, map_mul, map_ofNat]
    have h : (240 : (ZMod 5)⟦X⟧) = 0 := by
      rw [← map_ofNat C, show (240 : ZMod 5) = 0 by decide, map_zero]
    rw [h, zero_mul, add_zero]
  have h6 : φ (1 - 504 * divisorSeries 5) = 1 + S := by
    simp only [φ, map_sub, map_one, map_mul, map_ofNat]
    have h : (504 : (ZMod 5)⟦X⟧) = -1 := by
      rw [← map_ofNat C, show (504 : ZMod 5) = -1 by decide, map_neg, map_one]
    rw [h, divisorSeries_five_map]
    simp [S, φ]
  have ht := congrArg (Int.castRingHom (ZMod 5)) (tau_eisenstein_coeff n)
  have hd := congrArg (Int.castRingHom (ZMod 5)) (derivative_eisenstein_coeff n)
  simp only [map_mul, Int.coe_castRingHom, Int.cast_ofNat, Int.cast_natCast] at ht hd
  have hm (P : ℤ⟦X⟧) : ((coeff n P : ℤ) : ZMod 5) = coeff n (φ P) := by
    simp only [φ, coeff_map, Int.coe_castRingHom]
  rw [hm, map_sub, map_pow, map_pow] at ht
  change (1728 : ZMod 5) * (generalizedTau 24 n : ZMod 5) =
    coeff n (φ (1 + 240 * divisorSeries 3) ^ 3 - φ (1 - 504 * divisorSeries 5) ^ 2) at ht
  rw [h4, h6, one_pow] at ht
  rw [hm, hm, h2, map_sub, map_pow, h2, h4] at hd
  have hc : coeff n (1 + S) = (σ 1 n : ZMod 5) := by
    simp [S, φ, divisorSeries, coeff_one, hn.ne']
  rw [hc] at hd
  have h1728 : (1728 : ZMod 5) = 3 := by decide
  have h12 : (12 : ZMod 5) = 2 := by decide
  rw [h1728] at ht
  rw [h12] at hd
  apply (ZMod.intCast_eq_intCast_iff _ _ 5).mp
  push_cast
  rw [map_sub] at ht hd
  linear_combination (norm := (ring_nf; rw [show (5 : ZMod 5) = 0 by decide]; simp))
    2 * ht + 2 * hd

@[expose] public section

/-- **25-regular partitions modulo 5 and the divisor sum.** Let $R_{25}(m)$ denote the number of
partitions of $m$ in which no part is divisible by $25$, and let $\sigma(m)$ be the sum of the
positive divisors of $m$. For every positive integer $n$,
$R_{25}(n) \equiv (n + 1) \, \sigma(n + 1) \pmod 5$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Corollary 3 (`integers-2024-A39-cor-3`). -/
public theorem card_twentyfive_regular_modEq_mul_sigma (n : ℕ) (hn : 0 < n) :
    ((Nat.Partition.restricted (n) (¬ 25 ∣ ·)).card : ℤ) ≡ ((n + 1 : ℕ) : ℤ)
        * (ArithmeticFunction.sigma 1 (n + 1) : ℤ) [ZMOD 5] := by
  exact (ramanujanTau_succ_modEq_twentyfive_regular n hn).symm.trans
    (tau_mod_five (n + 1) (by omega))

end

end MetaMathlibExt
