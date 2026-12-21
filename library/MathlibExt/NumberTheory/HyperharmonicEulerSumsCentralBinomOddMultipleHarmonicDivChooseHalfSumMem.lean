/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
public import MathlibExt.NumberTheory.CentralBinomialBetaPartialFractions
public import MathlibExt.NumberTheory.HyperharmonicEulerCentralBinomial
public import MathlibExt.NumberTheory.HyperharmonicEulerSums
public import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne

/-!
# Central binomial odd harmonic sums at half-integer shifts

`MetaMathlibExt.centralBinom_oddMultipleHarmonic_div_choose_half_sum_mem` evaluates the
reciprocal-binomial weighted sums in the rational span of one and pi times the Euler sum period
algebra.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 7, third part.
-/

namespace MetaMathlibExt

@[expose] public section

open Real

section Helpers

open Finset Filter MeasureTheory Set
open scoped Topology NNReal

private noncomputable def harmonicCoeff (k n : ℕ) : ℂ :=
  generalizedHyperharmonic n k (1 / 2)

private noncomputable def periodSpace : Submodule ℚ ℂ where
  carrier := {z | ∃ q : ℚ, ∃ x ∈ eulerSumPeriodAlgebra, z = q + π * x}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨q, x, hx, rfl⟩ ⟨r, y, hy, rfl⟩
    refine ⟨q + r, x + y, add_mem hx hy, ?_⟩
    push_cast
    ring
  smul_mem' := by
    rintro r _ ⟨q, x, hx, rfl⟩
    refine ⟨r * q, (r : ℂ) * x, mul_mem (eulerSumPeriodAlgebra.algebraMap_mem r) hx, ?_⟩
    rw [Algebra.smul_def]
    change (r : ℂ) * _ = _
    push_cast
    ring

private lemma mem_periodSpace (z : ℂ) :
    z ∈ periodSpace ↔ ∃ q : ℚ, ∃ x ∈ eulerSumPeriodAlgebra, z = q + π * x :=
  Iff.rfl

private lemma rat_mem_periodSpace (q : ℚ) : (q : ℂ) ∈ periodSpace :=
  (mem_periodSpace _).mpr ⟨q, 0, zero_mem _, by simp⟩

private noncomputable def periodSeries : Submodule ℚ (ℕ → ℂ) where
  carrier := {f | Summable f ∧ (∑' n, f n) ∈ periodSpace}
  zero_mem' := ⟨summable_zero, by simp⟩
  add_mem' := by
    intro f g hf hg
    have h := hf.1.hasSum.add hg.1.hasSum
    exact ⟨h.summable, h.tsum_eq.symm ▸ add_mem hf.2 hg.2⟩
  smul_mem' := by
    intro q f hf
    have h := hf.1.hasSum.const_smul q
    exact ⟨h.summable, h.tsum_eq.symm ▸ Submodule.smul_mem _ q hf.2⟩

private lemma harmonic_rational_cast (n k : ℕ) (q : ℚ) :
    generalizedHyperharmonic n k (q : ℂ) =
      (((if k ≤ n then
        (∑ s ∈ (range n).powersetCard (n - k), ∏ j ∈ s, (q + j)) / n.factorial
        else 0 : ℚ)) : ℂ) := by
  unfold generalizedHyperharmonic
  split_ifs <;> push_cast <;> rfl

private lemma harmonic_zero_depth (r : ℂ) (n : ℕ) :
    generalizedHyperharmonic n 0 r = (∏ j ∈ range n, (r + j)) / n.factorial := by
  have h := powersetCard_self (range n)
  rw [card_range] at h
  simp [generalizedHyperharmonic, h]

private lemma integer_pole (k j : ℕ) (hj : 0 < j) :
    (fun n : ℕ => harmonicCoeff k n / ((n : ℂ) + j)) ∈ periodSeries := by
  have ht : (1 - (j : ℂ)).re < (k : ℝ) + 1 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re]
    linarith [(Nat.cast_pos.mpr hj : (0 : ℝ) < j), Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hs, _, he⟩ := hyperharmonicEulerSum_duality k 0 (1 / 2) (1 - j) (by norm_num) ht
  simp only [Nat.cast_zero, zero_add, zpow_one, sub_sub_cancel] at hs he
  refine ⟨(summable_nat_add_iff k).mp hs, ?_⟩
  change (∑' n, harmonicCoeff k n / ((n : ℂ) + j)) ∈ periodSpace
  simp only [hyperharmonicEulerSum_eq_tsum, zpow_one,
    show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num] at he
  have hfinite (n : ℕ) (hn : n ∉ range j) :
      generalizedHyperharmonic n 0 (1 - (j : ℂ)) /
        ((n : ℂ) + 1 / 2) ^ ((k : ℤ) + 1) = 0 := by
    rw [harmonic_zero_depth, prod_eq_zero (i := j - 1) (mem_range.mpr (by
      have := not_lt.mp (fun h => hn (mem_range.mpr h))
      omega))]
    · simp
    · rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      ring
  unfold harmonicCoeff
  rw [he, tsum_eq_sum hfinite]
  apply Submodule.sum_mem
  intro n _
  rw [show (1 - (j : ℂ)) = (((1 : ℚ) - j : ℚ) : ℂ) by push_cast; rfl,
    harmonic_rational_cast, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast]
  rw [show (n : ℂ) + 1 / 2 = (((n : ℚ) + 1 / 2 : ℚ) : ℂ) by push_cast; rfl,
    ← Rat.cast_pow, ← Rat.cast_div]
  exact rat_mem_periodSpace _

private lemma choose_weight_step (n m : ℕ) :
    (((n + (m + 1)).choose (m + 1) : ℕ) : ℂ) * (m + 1) =
      ((n + m).choose m : ℂ) * (n + (m + 1)) := by
  exact_mod_cast (show (n + (m + 1)).choose (m + 1) * (m + 1) =
    (n + m).choose m * (n + (m + 1)) by
    rw [← Nat.add_assoc, ← Nat.add_one_mul_choose_eq, mul_comm])

private noncomputable def weightedCoeff (k m n : ℕ) : ℂ :=
  harmonicCoeff k n / ((n + m).choose m : ℂ)

private lemma weightedCoeff_zero (k n : ℕ) : weightedCoeff k 0 n = harmonicCoeff k n := by
  simp [weightedCoeff]

private lemma weightedCoeff_succ (k m n : ℕ) :
    weightedCoeff k (m + 1) n = (m + 1) * (weightedCoeff k m n / (n + (m + 1))) := by
  have h (i : ℕ) : ((n + i).choose i : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i ≤ n + i)).ne'
  have hn : (n : ℂ) + (m + 1) ≠ 0 := by exact_mod_cast (by omega : n + (m + 1) ≠ 0)
  unfold weightedCoeff
  field_simp [h, hn]
  linear_combination -harmonicCoeff k n * choose_weight_step n m

private lemma weighted_integer_pole (k m j : ℕ) (hj : m < j) :
    (fun n : ℕ => weightedCoeff k m n / ((n : ℂ) + j)) ∈ periodSeries := by
  induction m generalizing j with
  | zero => simpa only [weightedCoeff_zero] using integer_pole k j hj
  | succ m ih =>
    let q : ℚ := (m + 1) / ((j : ℚ) - (m + 1))
    have h := Submodule.smul_mem periodSeries q
      (sub_mem (ih (m + 1) (by omega)) (ih j (by omega)))
    convert h using 1
    ext n
    have hdiff : (j : ℂ) - (m + 1) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast (show j ≠ m + 1 by omega))
    have hn : (n : ℂ) + (m + 1) ≠ 0 := by exact_mod_cast (by omega : n + (m + 1) ≠ 0)
    have hnj : (n : ℂ) + j ≠ 0 := by exact_mod_cast (by omega : n + j ≠ 0)
    rw [weightedCoeff_succ]
    simp only [Pi.smul_apply, Pi.sub_apply, Algebra.smul_def]
    rw [show algebraMap ℚ ℂ q = (q : ℂ) from rfl]
    dsimp [q]
    push_cast
    field_simp
    ring

private lemma weighted_half_poles (k : ℕ) (a : ℚ)
    (ha : ∀ j : ℕ, (a : ℂ) ≠ (j : ℂ)) (hn : ∀ n : ℕ, (n : ℂ) + (a : ℂ) ≠ 0)
    (hbase : ∀ p : ℕ, 0 < p →
      (fun n : ℕ => harmonicCoeff k n / ((n : ℂ) + (a : ℂ)) ^ p) ∈ periodSeries)
    (m p : ℕ) (hp : 0 < p) :
    (fun n : ℕ => weightedCoeff k m n / ((n : ℂ) + (a : ℂ)) ^ p) ∈ periodSeries := by
  induction m generalizing p with
  | zero => simpa only [weightedCoeff_zero] using hbase p hp
  | succ m ih =>
    have step (p : ℕ) (hprev : (fun n : ℕ =>
        weightedCoeff k m n / ((n : ℂ) + (m + 1)) / ((n : ℂ) + (a : ℂ)) ^ p) ∈ periodSeries)
        (hnext : (fun n : ℕ =>
          weightedCoeff k m n / ((n : ℂ) + (a : ℂ)) ^ (p + 1)) ∈ periodSeries) :
        (fun n : ℕ =>
          weightedCoeff k m n / ((n : ℂ) + (m + 1)) / ((n : ℂ) + (a : ℂ)) ^ (p + 1))
          ∈ periodSeries := by
      let q : ℚ := (((m + 1 : ℕ) : ℚ) - a)⁻¹
      have h := Submodule.smul_mem periodSeries q (sub_mem hnext hprev)
      convert h using 1
      ext n
      simp only [Pi.smul_apply, Pi.sub_apply, Algebra.smul_def]
      rw [show algebraMap ℚ ℂ q = (q : ℂ) from rfl]
      have hma : (m : ℂ) + 1 - (a : ℂ) ≠ 0 := by
        simpa using sub_ne_zero.mpr (ha (m + 1)).symm
      have hnm : (n : ℂ) + (m + 1) ≠ 0 := by exact_mod_cast (by omega : n + (m + 1) ≠ 0)
      dsimp [q]
      push_cast
      rw [pow_succ]
      field_simp [hn n]
      ring
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have aux (l : ℕ) : (fun n : ℕ =>
        weightedCoeff k m n / ((n : ℂ) + (m + 1)) / ((n : ℂ) + (a : ℂ)) ^ l)
          ∈ periodSeries := by
      induction l with
      | zero =>
        simpa only [pow_zero, div_one, Nat.cast_succ] using
          weighted_integer_pole k m (m + 1) (by omega)
      | succ l hl => exact step l hl (ih (l + 1) (by omega))
    have h := Submodule.smul_mem periodSeries (((m + 1 : ℕ) : ℚ)) (aux (p + 1))
    convert h using 1
    ext n
    rw [weightedCoeff_succ]
    simp [Algebra.smul_def, mul_div_assoc]

private lemma multichoose_product_complex (r : ℂ) (n : ℕ) :
    Ring.multichoose r n = (∏ j ∈ range n, (r + j)) / n.factorial := by
  have hprod : (ascPochhammer ℕ n).smeval r = ∏ j ∈ range n, (r + j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ih, prod_range_succ]
      simp [Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast]
  apply (eq_div_iff (by exact_mod_cast n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0)).mpr
  rw [mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer, hprod]

private lemma multichoose_cast_real (r : ℝ) (n : ℕ) :
    Complex.ofReal (Ring.multichoose r n) = Ring.multichoose (r : ℂ) n :=
  Ring.map_multichoose Complex.ofRealHom r n

private lemma multichoose_nonneg_real (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ Ring.multichoose r n := by
  have h : Ring.multichoose r n = (∏ j ∈ range n, (r + j)) / n.factorial := by
    apply Complex.ofReal_injective
    push_cast
    rw [multichoose_cast_real, multichoose_product_complex]
  rw [h]
  exact div_nonneg (prod_nonneg fun j _ => by positivity) (by positivity)

private lemma norm_multichoose_le (r : ℂ) (n : ℕ) :
    ‖Ring.multichoose r n‖ ≤ Ring.multichoose ‖r‖ n := by
  rw [← Complex.norm_of_nonneg (multichoose_nonneg_real ‖r‖ (norm_nonneg _) n),
    multichoose_cast_real, multichoose_product_complex, multichoose_product_complex]
  simp only [norm_div, norm_prod, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add,
    Complex.norm_of_nonneg (add_nonneg (norm_nonneg r) (Nat.cast_nonneg j))]
  simpa only [Complex.ofReal_natCast, Complex.norm_natCast] using norm_add_le r (j : ℂ)

private noncomputable def betaGamma (a b : ℂ) : ℂ :=
  Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)

private lemma beta_series (a r : ℂ) (ha : 0 < a.re) (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => Ring.multichoose r n / ((n : ℂ) + a)) (betaGamma a (1 - r)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let F (n : ℕ) (t : ℝ) := Ring.multichoose r n * (t : ℂ) ^ (n + a - 1)
  let M (n : ℕ) (t : ℝ) := t ^ (a.re - 1) * (Ring.multichoose ‖r‖ n * t ^ n)
  let G (t : ℝ) := (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (-r)
  have hM (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasSum (fun n => M n t) (t ^ (a.re - 1) * (1 - t) ^ (-‖r‖)) := by
    have hm : t ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ENNReal.ofReal_lt_one.mpr ht.2
    have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ‖r‖).hasSum hm
    rw [zero_add] at hs
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Ring.multichoose_eq,
      one_div, ← Real.rpow_neg (sub_nonneg.mpr ht.2.le)] at hs
    exact hs.mul_left _
  have hF (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasSum (fun n => F n t) (G t) := by
    have hm : (t : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_of_nonneg ht.1.le]
      exact ENNReal.ofReal_lt_one.mpr ht.2
    have hs := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero r).hasSum hm
    rw [zero_add] at hs
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← Ring.multichoose_eq,
      one_div, ← Complex.cpow_neg] at hs
    apply (hs.mul_left ((t : ℂ) ^ (a - 1))).congr_fun
    intro n
    dsimp only [F]
    rw [show ((n : ℂ) + a - 1) = (a - 1) + n by ring,
      Complex.cpow_add _ _ (by exact_mod_cast ht.1.ne'), Complex.cpow_natCast]
    ring
  have hμ : ∀ᵐ t ∂μ, t ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hbound (n : ℕ) : ∀ᵐ t ∂μ, ‖F n t‖ ≤ M n t := by
    filter_upwards [hμ] with t ht
    dsimp only [F, M]
    rw [show ((n : ℂ) + a - 1) = (a - 1) + n by ring,
      Complex.cpow_add _ _ (by exact_mod_cast ht.1.ne'), Complex.cpow_natCast,
      norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg ht.1.le,
      Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (norm_multichoose_le r n) (pow_nonneg ht.1.le n))
      (Real.rpow_nonneg ht.1.le _)
  have hpos : 0 < (1 - (‖r‖ : ℝ) : ℝ) := sub_pos.mpr hr
  have hi : Integrable (fun t : ℝ => ∑' n, M n t) μ := by
    have hc := Complex.betaIntegral_convergent (u := (a.re : ℂ))
      (v := ((1 - ‖r‖ : ℝ) : ℂ)) (by simpa using ha) (by simpa using hpos)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc] at hc
    apply hc.norm.congr
    filter_upwards [hμ] with t ht
    rw [(hM t ht).tsum_eq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
      show ((1 : ℂ) - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
    simp [sub_sub_cancel_left]
  have hs := hasSum_integral_of_dominated_convergence (μ := μ) (F := F) (f := G) M
    (fun n => (show Measurable (F n) by dsimp [F]; fun_prop).aestronglyMeasurable)
    hbound (hμ.mono fun t ht => (hM t ht).summable) hi (hμ.mono hF)
  have hβ : ∫ t, G t ∂μ = betaGamma a (1 - r) := by
    rw [betaGamma, ← Complex.betaIntegral_eq_Gamma_mul_div a (1 - r) ha (by
      simpa only [Complex.sub_re, Complex.one_re, sub_pos] using
        lt_of_le_of_lt (Complex.re_le_norm r) hr),
      Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc]
    simp [μ, G, sub_sub_cancel_left]
  rw [hβ] at hs
  apply hs.congr_fun
  intro n
  have hn : 0 < ((n : ℂ) + a).re := by simpa using add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) ha
  dsimp only [F]
  rw [integral_const_mul]
  have he : (∫ t : ℝ, (t : ℂ) ^ ((n : ℂ) + a - 1) ∂μ) =
      Complex.betaIntegral ((n : ℂ) + a) 1 := by
    simp [μ, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc]
  rw [he, Complex.betaIntegral_eval_one_right hn]
  ring

-- Absolute convergence at a positive radius permits summing the coefficient columns.
private lemma hasFPowerSeriesOnBall_tsum
    (b : ℕ → ℕ → ℂ) (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hb : Summable (fun j : ℕ × ℕ => ‖b j.1 j.2‖ * (ρ : ℝ) ^ j.2))
    (hf : ∀ x : ℂ, ‖x‖ < ρ → f (a + x) = ∑' n, ∑' j, b n j * x ^ j) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ (fun j => ∑' n, b n j)) a ρ := by
  have hc (j : ℕ) : Summable (fun n => ‖b n j‖ * (ρ : ℝ) ^ j) :=
    hb.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hcol (j : ℕ) : Summable (fun n => ‖b n j‖) := by
    have hne : (ρ : ℝ) ^ j ≠ 0 := pow_ne_zero j (by exact_mod_cast hρ.ne')
    simpa only [mul_assoc, mul_inv_cancel₀ hne, mul_one] using
      (hc j).mul_right (((ρ : ℝ) ^ j)⁻¹)
  refine ⟨?_, by exact_mod_cast hρ, ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable
    simp only [FormalMultilinearSeries.ofScalars_norm]
    have hswap := hb.comp_injective (Equiv.prodComm ℕ ℕ).injective
    have hcs := (summable_prod_of_nonneg (f := fun j : ℕ × ℕ =>
      ‖b j.2 j.1‖ * (ρ : ℝ) ^ j.1) (fun _ => by positivity)).mp hswap
    refine hcs.2.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    change _ ≤ ∑' n, ‖b n j‖ * (ρ : ℝ) ^ j
    rw [tsum_mul_right]
    gcongr
    exact norm_tsum_le_tsum_norm (hcol j)
  · intro x hx
    have hlt : ‖x‖ < ρ := by
      simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
        ← NNReal.coe_lt_coe, coe_nnNorm] using hx
    have ht : Summable (fun j : ℕ × ℕ => b j.1 j.2 * x ^ j.2) := by
      apply hb.of_norm_bounded
      intro j
      rw [norm_mul, norm_pow]
      gcongr
    have H := ht.hasSum
    have hfib := H.prod_fiberwise (fun n =>
      (ht.comp_injective (fun _ _ h => (Prod.mk.inj h).2)).hasSum)
    have hflip := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr H).prod_fiberwise (fun j =>
      ((hcol j).of_norm.mul_right (x ^ j)).hasSum)
    rw [hf x hlt, (by simpa only [Function.comp_def] using hfib.tsum_eq :
      (∑' n, ∑' j, b n j * x ^ j) = _)]
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, tsum_mul_right] using hflip

private def gammaDomain : Set ℂ := (Set.range fun n : ℕ => -(n : ℂ))ᶜ

private lemma mem_gammaDomain (a : ℂ) : a ∈ gammaDomain ↔ ∀ n : ℕ, (n : ℂ) + a ≠ 0 := by
  simp only [gammaDomain, Set.mem_compl_iff, Set.mem_range, not_exists]
  exact ⟨fun h n hn => h n (by linear_combination -hn),
    fun h n hn => h n (by linear_combination -hn)⟩

private lemma gammaDomain_open : IsOpen gammaDomain := by
  have h : Topology.IsClosedEmbedding (fun n : ℕ => -(n : ℂ)) := by
    have he : (Homeomorph.neg ℂ) ∘ Complex.ofReal ∘ ((↑) : ℕ → ℝ) =
        fun n : ℕ => -(n : ℂ) := by
      funext n
      change -(Complex.ofReal (n : ℝ)) = -(n : ℂ)
      rw [Complex.ofReal_natCast]
    rw [← he]
    exact (Homeomorph.neg ℂ).isClosedEmbedding.comp
      (Complex.isometry_ofReal.isClosedEmbedding.comp Nat.isClosedEmbedding_coe_real)
  exact h.isClosed_range.isOpen_compl

private lemma gammaDomain_re_pos {a : ℂ} (ha : 0 < a.re) : a ∈ gammaDomain := by
  rw [mem_gammaDomain]
  intro n h
  have h' := congrArg Complex.re h
  simp at h'
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma resolvent_norm_summable (b : ℕ → ℂ)
    (hb : Summable (fun n : ℕ => ‖b n‖ / ((n : ℝ) + 1))) (a : ℂ) :
    Summable (fun n : ℕ => ‖b n‖ / ‖(n : ℂ) + a‖) := by
  refine (hb.mul_left 2).of_norm_bounded_eventually_nat ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖a‖ + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle := norm_sub_norm_le (n : ℂ) (-a)
  rw [norm_neg, sub_neg_eq_add, Complex.norm_natCast] at hle
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < ((n : ℝ) + 1) / 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, mul_comm (2 : ℝ),
    ← div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hpos (by linarith)

private lemma resolvent_powerSeries (b : ℕ → ℂ)
    (hb : Summable (fun n : ℕ => ‖b n‖ / ((n : ℝ) + 1))) (a : ℂ) (ha : a ∈ gammaDomain) :
    HasFPowerSeriesAt (fun z : ℂ => ∑' n : ℕ, b n / ((n : ℂ) + z))
      (.ofScalars ℂ (fun j => ∑' n : ℕ, (-1 : ℂ) ^ j * b n / ((n : ℂ) + a) ^ (j + 1))) a := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp gammaDomain_open a ha
  let ρ : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hρ : 0 < ρ := by exact (half_pos hε : 0 < ε / 2)
  have hbound (n : ℕ) : 2 * (ρ : ℝ) ≤ ‖(n : ℂ) + a‖ := by
    have hnot : -(n : ℂ) ∉ gammaDomain := by simp [gammaDomain]
    have hn : -(n : ℂ) ∉ Metric.ball a ε := fun h => hnot (hball h)
    have he : ε ≤ ‖(n : ℂ) + a‖ := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt,
        show -(n : ℂ) - a = -((n : ℂ) + a) by ring, norm_neg] at hn
      exact hn
    change 2 * (ε / 2) ≤ _
    linarith
  have hne := (mem_gammaDomain a).mp ha
  let c (n j : ℕ) : ℂ := (-1) ^ j * b n / ((n : ℂ) + a) ^ (j + 1)
  let g (n : ℕ) : ℝ := ‖b n‖ / ‖(n : ℂ) + a‖
  have hgeo : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hprod : Summable (fun j : ℕ × ℕ => g j.1 * (1 / 2 : ℝ) ^ j.2) :=
    (summable_prod_of_nonneg (f := fun j : ℕ × ℕ => g j.1 * (1 / 2 : ℝ) ^ j.2)
      (fun j => mul_nonneg (by dsimp [g]; positivity) (by positivity))).mpr
      ⟨fun n => hgeo.mul_left (g n), by
        change Summable (fun n : ℕ => ∑' j : ℕ, g n * (1 / 2 : ℝ) ^ j)
        simp only [tsum_mul_left]
        exact (resolvent_norm_summable b hb a).mul_right _⟩
  have hcs : Summable (fun j : ℕ × ℕ => ‖c j.1 j.2‖ * (ρ : ℝ) ^ j.2) := by
    refine hprod.of_nonneg_of_le (fun _ => by positivity) (fun ⟨n, j⟩ => ?_)
    dsimp only [c]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, pow_succ]
    calc
      _ = g n * ((ρ : ℝ) / ‖(n : ℂ) + a‖) ^ j := by
        dsimp only [g]
        rw [div_pow]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := by
        have hdiv : (ρ : ℝ) / ‖(n : ℂ) + a‖ ≤ 1 / 2 :=
          (div_le_iff₀ (norm_pos_iff.mpr (hne n))).mpr (by linarith [hbound n])
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv _) (by
          dsimp only [g]
          positivity)
  apply (hasFPowerSeriesOnBall_tsum c _ a ρ hρ hcs ?_).hasFPowerSeriesAt
  intro x hx
  apply tsum_congr
  intro n
  have hn := hne n
  have hlt : ‖-x / ((n : ℂ) + a)‖ < 1 := by
    rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hn)]
    linarith [hbound n, show 0 ≤ (ρ : ℝ) from ρ.coe_nonneg]
  have hs := (hasSum_geometric_of_norm_lt_one hlt).mul_left (b n / ((n : ℂ) + a))
  have hval : (b n / ((n : ℂ) + a)) * (1 - -x / ((n : ℂ) + a))⁻¹ =
      b n / ((n : ℂ) + (a + x)) := by
    rw [one_sub_div hn, inv_div, sub_neg_eq_add, div_mul_div_cancel₀ hn, add_assoc]
  rw [hval] at hs
  apply (hs.congr_fun (fun j => ?_)).tsum_eq.symm
  dsimp only [c]
  rw [div_pow, neg_pow, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma beta_series_continued (a r : ℂ) (ha : a ∈ gammaDomain) (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => Ring.multichoose r n / ((n : ℂ) + a)) (betaGamma a (1 - r)) := by
  let b := Ring.multichoose r
  have hb : Summable (fun n : ℕ => ‖b n‖ / ((n : ℝ) + 1)) := by
    refine (beta_series 1 r (by norm_num) hr).summable.norm.congr (fun n => ?_)
    rw [norm_div, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity)]
  have hs : Summable (fun n : ℕ => b n / ((n : ℂ) + a)) := by
    apply (resolvent_norm_summable b hb a).of_norm_bounded
    intro n
    rw [norm_div]
  refine hs.hasSum_iff.mpr ?_
  have hleft : AnalyticOnNhd ℂ (fun z : ℂ => ∑' n : ℕ, b n / ((n : ℂ) + z)) gammaDomain :=
    fun z hz => (resolvent_powerSeries b hb z hz).analyticAt
  have hright : AnalyticOnNhd ℂ (fun z => betaGamma z (1 - r)) gammaDomain := by
    intro z hz
    unfold betaGamma
    simp only [div_eq_mul_inv]
    apply ((Complex.analyticAt_Gamma z (by simpa [gammaDomain, eq_comm] using hz)).mul
      analyticAt_const).mul
    exact (Complex.differentiable_one_div_Gamma.analyticAt _).comp
      (analyticAt_id.add analyticAt_const)
  have hc : IsPreconnected gammaDomain :=
    ((Set.countable_range (fun n : ℕ => -(n : ℂ))).isConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  refine hleft.eqOn_of_preconnected_of_eventuallyEq hright hc
    (gammaDomain_re_pos (a := 1) (by norm_num)) ?_ ha
  filter_upwards [(isOpen_Ioi.preimage Complex.continuous_re).mem_nhds
    (show (1 : ℂ).re ∈ Ioi (0 : ℝ) by norm_num)] with z hz
  exact (beta_series z r hz hr).tsum_eq

private lemma coeff_eq_iteratedDeriv {f : ℂ → ℂ} {a : ℂ} {c : ℕ → ℂ}
    (h : HasFPowerSeriesAt f (.ofScalars ℂ c) a) (j : ℕ) :
    c j = iteratedDeriv j f a / j.factorial :=
  congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).mp
    (h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt)) j

private lemma harmonicCoeff_real (k n : ℕ) :
    harmonicCoeff k n = (((2 * n).choose n * oddMultipleHarmonic k n / 4 ^ n : ℝ) : ℂ) := by
  unfold harmonicCoeff
  rw [generalizedHyperharmonic_half_eq]
  push_cast
  ring

private lemma harmonicCoeff_nonneg (k n : ℕ) :
    0 ≤ ((2 * n).choose n * oddMultipleHarmonic k n / 4 ^ n : ℝ) := by
  apply div_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
  unfold oddMultipleHarmonic
  apply sum_nonneg
  intro s hs
  apply prod_nonneg
  intro j hj
  have hj' := (mem_Icc.mp ((mem_powersetCard.mp hs).1 hj)).1
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj'
  exact inv_nonneg.mpr (by linarith)

private lemma harmonicCoeff_hasSum (n : ℕ) (x : ℂ) :
    HasSum (fun k : ℕ => harmonicCoeff k n * x ^ k) (Ring.multichoose (1 / 2 + x) n) := by
  let P : Polynomial ℂ :=
    ∏ j ∈ range n, (Polynomial.X (R := ℂ) + Polynomial.C ((1 / 2 : ℂ) + (j : ℂ)))
  have hdeg : P.natDegree ≤ n := by
    exact (Polynomial.natDegree_prod_le _ _).trans (by
      simp only [Polynomial.natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one,
        le_rfl])
  have hcoeff (k : ℕ) : harmonicCoeff k n = P.coeff k / n.factorial := by
    unfold harmonicCoeff generalizedHyperharmonic
    split_ifs with h
    · dsimp only [P]
      rw [Finset.prod_X_add_C_coeff _ _ (by simpa using h), card_range]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), zero_div]
  have heval : P.eval x / n.factorial = Ring.multichoose (1 / 2 + x) n := by
    rw [multichoose_product_complex]
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    exact prod_congr rfl (fun _ _ => by ring)
  rw [← heval, Polynomial.eval_eq_sum_range' (by omega : P.natDegree < n + 1), sum_div]
  simp_rw [hcoeff, div_mul_eq_mul_div]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have hkn : P.natDegree < k := by
    rw [Finset.mem_range, not_lt] at hk
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkn, zero_mul, zero_div]

private lemma beta_order_powerSeries (a : ℂ) (ha : a ∈ gammaDomain) :
    HasFPowerSeriesAt (fun x : ℂ => betaGamma a (1 / 2 - x))
      (.ofScalars ℂ (fun k => ∑' n : ℕ, harmonicCoeff k n / ((n : ℂ) + a))) 0 := by
  let ρ : ℝ≥0 := 1 / 4
  let c (n k : ℕ) : ℂ := harmonicCoeff k n / ((n : ℂ) + a)
  have hρ : 0 < ρ := by norm_num [ρ]
  have hrow (n : ℕ) : HasSum (fun k : ℕ => ‖c n k‖ * (ρ : ℝ) ^ k)
      (‖Ring.multichoose (3 / 4 : ℂ) n‖ / ‖(n : ℂ) + a‖) := by
    have hs := harmonicCoeff_hasSum n (ρ : ℝ)
    norm_num [ρ] at hs
    have hq (x : ℝ) (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg hx
    have hreal := Complex.hasSum_re hs
    have htarget : ‖Ring.multichoose (3 / 4 : ℂ) n‖ =
        (Ring.multichoose (3 / 4 : ℂ) n).re := by
      rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, ← multichoose_cast_real,
        Complex.norm_of_nonneg (multichoose_nonneg_real _ (by norm_num) _), Complex.ofReal_re]
    rw [htarget]
    apply (hreal.div_const ‖(n : ℂ) + a‖).congr_fun
    intro k
    dsimp only [c]
    rw [norm_div, harmonicCoeff_real, hq _ (harmonicCoeff_nonneg k n)]
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    have hρ' : (ρ : ℝ) = 1 / 4 := by norm_num [ρ]
    rw [hρ']
    ring
  have hb : Summable (fun n : ℕ => ‖Ring.multichoose (3 / 4 : ℂ) n‖ / ((n : ℝ) + 1)) := by
    have hs := (beta_series 1 (3 / 4) (by norm_num) (by
      rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num)).summable.norm
    refine hs.congr (fun n => ?_)
    rw [norm_div, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity)]
  have hc := (summable_prod_of_nonneg (f := fun j : ℕ × ℕ =>
    ‖c j.1 j.2‖ * (ρ : ℝ) ^ j.2) (fun _ => by positivity)).mpr
    ⟨fun n => (hrow n).summable, (resolvent_norm_summable _ hb a).congr
      (fun n => (hrow n).tsum_eq.symm)⟩
  apply (hasFPowerSeriesOnBall_tsum c _ 0 ρ hρ hc ?_).hasFPowerSeriesAt
  intro x hx
  have hr : ‖(1 / 2 : ℂ) + x‖ < 1 := by
    have h := norm_add_le (1 / 2 : ℂ) x
    norm_num [norm_div] at h
    norm_num [ρ] at hx
    linarith
  rw [zero_add, show (1 / 2 - x : ℂ) = 1 - (1 / 2 + x) by ring,
    ← (beta_series_continued a (1 / 2 + x) ha hr).tsum_eq]
  apply tsum_congr
  intro n
  symm
  apply ((harmonicCoeff_hasSum n x).div_const ((n : ℂ) + a)).congr_fun
    (fun k => by dsimp only [c]; ring) |>.tsum_eq

private lemma rat_mem_periodAlgebra (q : ℚ) : (q : ℂ) ∈ eulerSumPeriodAlgebra :=
  eulerSumPeriodAlgebra.algebraMap_mem q

private lemma zeta_mem_periodAlgebra (j : ℕ) (hj : 1 < j) :
    riemannZeta (j : ℂ) ∈ eulerSumPeriodAlgebra := by
  by_cases he : j % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = 2 * k := ⟨j / 2, by omega⟩
    push_cast
    rw [riemannZeta_two_mul_nat (by omega : k ≠ 0), pow_mul]
    have hh : (-1 : ℂ) ∈ eulerSumPeriodAlgebra := neg_mem (one_mem _)
    have h2 : (2 : ℂ) ∈ eulerSumPeriodAlgebra := by norm_cast; exact rat_mem_periodAlgebra 2
    have hz : ((2 * k).factorial : ℂ)⁻¹ ∈ eulerSumPeriodAlgebra := by
      simpa only [Rat.cast_inv, Rat.cast_natCast] using
        rat_mem_periodAlgebra (((2 * k).factorial : ℚ)⁻¹)
    rw [div_eq_mul_inv]
    exact mul_mem (mul_mem (mul_mem (mul_mem (pow_mem hh _) (pow_mem h2 _))
      (pow_mem generators_mem_eulerSumPeriodAlgebra.2.1 _)) (rat_mem_periodAlgebra _)) hz
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = 2 * k + 3 := ⟨(j - 3) / 2, by omega⟩
    push_cast
    exact generators_mem_eulerSumPeriodAlgebra.2.2 k

-- All derivatives at zero belong to the period algebra.
private structure PeriodJet (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  mem : ∀ j : ℕ, iteratedDeriv j f 0 ∈ eulerSumPeriodAlgebra

private lemma PeriodJet.congr {f g : ℂ → ℂ} (hf : PeriodJet f) (h : f =ᶠ[𝓝 0] g) :
    PeriodJet g :=
  ⟨hf.analytic.congr h, fun j => h.iteratedDeriv_eq j ▸ hf.mem j⟩

private lemma PeriodJet.mul {f g : ℂ → ℂ} (hf : PeriodJet f) (hg : PeriodJet g) :
    PeriodJet (fun x => f x * g x) := by
  refine ⟨hf.analytic.mul hg.analytic, fun j => ?_⟩
  rw [iteratedDeriv_fun_mul hf.analytic.contDiffAt hg.analytic.contDiffAt]
  exact Subalgebra.sum_mem _ (fun i _ =>
    mul_mem (mul_mem (eulerSumPeriodAlgebra.natCast_mem _) (hf.mem i)) (hg.mem (j - i)))

private lemma PeriodJet.const {c : ℂ} (hc : c ∈ eulerSumPeriodAlgebra) :
    PeriodJet (fun _ => c) := by
  refine ⟨analyticAt_const, fun j => ?_⟩
  cases j with
  | zero => simpa using hc
  | succ j => simp [iteratedDeriv_const]

private lemma PeriodJet.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, PeriodJet (f i)) : PeriodJet (fun x => ∑ i ∈ s, f i x) := by
  refine ⟨analyticAt_fun_sum s (fun i hi => (hf i hi).analytic), fun j => ?_⟩
  rw [iteratedDeriv_fun_sum (fun i hi => (hf i hi).analytic.contDiffAt)]
  exact Subalgebra.sum_mem _ (fun i hi => (hf i hi).mem j)

private lemma PeriodJet.iterated {f : ℂ → ℂ} (hf : PeriodJet f) (j : ℕ) :
    PeriodJet (iteratedDeriv j f) := by
  refine ⟨by simpa only [iteratedDeriv_eq_iterate] using hf.analytic.iterated_deriv j, fun l => ?_⟩
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  exact hf.mem _

private lemma PeriodJet.affine (q : ℚ) : PeriodJet (fun x => (q : ℂ) + x) := by
  refine ⟨analyticAt_const.add analyticAt_id, fun j => ?_⟩
  cases j with
  | zero => simpa using rat_mem_periodAlgebra q
  | succ j =>
    rw [iteratedDeriv_const_add (by omega) (q : ℂ), iteratedDeriv_fun_id_zero]
    split_ifs <;> simp

private lemma PeriodJet.affine_inv (q : ℚ) (hq : q ≠ 0) :
    PeriodJet (fun x => ((q : ℂ) + x)⁻¹) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have h := (Complex.one_div_sub_hasFPowerSeriesOnBall_zero (z := -(q : ℂ))
    (neg_ne_zero.mpr hq')).hasFPowerSeriesAt
  have he : (fun x : ℂ => ((q : ℂ) + x)⁻¹) = fun x => -1 * (1 / (-(q : ℂ) - x)) := by
    funext x
    rw [show -(q : ℂ) - x = -((q : ℂ) + x) by ring, one_div, inv_neg]
    ring
  refine ⟨by rw [he]; exact analyticAt_const.mul h.analyticAt, fun j => ?_⟩
  rw [he, iteratedDeriv_const_mul_field]
  have hc := coeff_eq_iteratedDeriv h j
  rw [← (eq_div_iff (by exact_mod_cast j.factorial_ne_zero : (j.factorial : ℂ) ≠ 0)).mp hc]
  have hrat : ((-(q : ℂ)) ^ (j + 1))⁻¹ ∈ eulerSumPeriodAlgebra := by
    simpa only [Rat.cast_inv, Rat.cast_neg, Rat.cast_pow] using
      rat_mem_periodAlgebra (((-q) ^ (j + 1))⁻¹)
  exact mul_mem (neg_mem (one_mem _)) (mul_mem hrat (eulerSumPeriodAlgebra.natCast_mem _))

private lemma PeriodJet.of_deriv {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : PeriodJet g)
    (h0 : f 0 ∈ eulerSumPeriodAlgebra) (hd : deriv f =ᶠ[𝓝 0] fun x => f x * g x) :
    PeriodJet f := by
  refine ⟨hf, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simpa using h0
    | succ j =>
      rw [iteratedDeriv_succ', hd.iteratedDeriv_eq j,
        iteratedDeriv_fun_mul hf.contDiffAt hg.analytic.contDiffAt]
      apply Subalgebra.sum_mem
      intro i hi
      exact mul_mem (mul_mem (eulerSumPeriodAlgebra.natCast_mem _)
        (ih i (Finset.mem_range.mp hi))) (hg.mem _)

private lemma shifted_digamma_jet (a : ℂ) (ha : a = 1 / 2 ∨ a = 1) :
    PeriodJet (fun x => Complex.digamma (a + x) + (Real.eulerMascheroniConstant : ℂ)) := by
  have hp : 0 < a.re := by rcases ha with rfl | rfl <;> norm_num
  have hdig : AnalyticAt ℂ (fun x : ℂ => Complex.digamma (a + x)) 0 := by
    have h := Complex.analyticAt_digamma a (by
      simpa [gammaDomain, eq_comm] using gammaDomain_re_pos hp)
    exact (by simpa using h : AnalyticAt ℂ Complex.digamma (a + 0)).comp
      (analyticAt_const.add analyticAt_id)
  refine ⟨hdig.add analyticAt_const, fun j => ?_⟩
  cases j with
  | zero =>
    simp only [iteratedDeriv_zero, add_zero]
    rcases ha with rfl | rfl
    · have hlog : (Real.log 2 : ℂ) = Complex.log 2 := by
        simpa only [Complex.ofReal_ofNat] using
          Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)
      rw [Complex.digamma_one_half, sub_add_cancel, ← hlog]
      exact mul_mem (neg_mem (eulerSumPeriodAlgebra.natCast_mem 2))
        generators_mem_eulerSumPeriodAlgebra.1
    · simp [Complex.digamma_one]
  | succ j =>
    rw [show (fun x => Complex.digamma (a + x) + (Real.eulerMascheroniConstant : ℂ)) =
        fun x => (Real.eulerMascheroniConstant : ℂ) + Complex.digamma (a + x) by
      funext x; exact add_comm _ _,
      iteratedDeriv_const_add (by omega), iteratedDeriv_comp_const_add]
    simp only [add_zero]
    have hz := zeta_mem_periodAlgebra (j + 2) (by omega)
    have hs : (-1 : ℂ) ^ (j + 1 + 1) * (j + 1).factorial ∈ eulerSumPeriodAlgebra :=
      mul_mem (pow_mem (neg_mem (one_mem _)) _) (eulerSumPeriodAlgebra.natCast_mem _)
    rcases ha with rfl | rfl
    · rw [Complex.iteratedDeriv_digamma (by omega) (by norm_num),
        (hasSum_one_div_nat_add_half_pow (j + 2) (by omega)).tsum_eq]
      exact mul_mem hs (mul_mem
        (sub_mem (pow_mem (eulerSumPeriodAlgebra.natCast_mem 2) _) (one_mem _)) hz)
    · rw [Complex.iteratedDeriv_digamma_one (by omega)]
      have heq : ((j + 2 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
      rw [heq] at hz
      exact mul_mem hs hz

private noncomputable def normalizedGamma (a x : ℂ) : ℂ :=
  Complex.Gamma (a + x) * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * x) /
    Complex.Gamma (1 / 2)

private noncomputable def normalizedInvGamma (a x : ℂ) : ℂ :=
  (Complex.Gamma (a + x))⁻¹ * Complex.exp (-(Real.eulerMascheroniConstant : ℂ) * x)

private lemma normalizedGamma_analytic {a : ℂ} (ha : a ∈ gammaDomain) :
    AnalyticAt ℂ (normalizedGamma a) 0 := by
  have h := Complex.analyticAt_Gamma a (by simpa [gammaDomain, eq_comm] using ha)
  have hcomp := (by simpa using h : AnalyticAt ℂ Complex.Gamma (a + 0)).comp
    (analyticAt_const.add analyticAt_id)
  exact (hcomp.mul (by fun_prop)).div analyticAt_const
    (Complex.Gamma_ne_zero_of_re_pos (by norm_num))

private lemma normalizedInvGamma_analytic (a : ℂ) :
    AnalyticAt ℂ (normalizedInvGamma a) 0 :=
  ((Complex.differentiable_one_div_Gamma.analyticAt (a + 0)).comp
    (analyticAt_const.add analyticAt_id)).mul (by fun_prop)

private lemma gamma_deriv_at {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.Gamma (Complex.Gamma z * Complex.digamma z) z := by
  have ha := Complex.analyticAt_Gamma z (by
    simpa [gammaDomain, eq_comm] using gammaDomain_re_pos hz)
  convert ha.differentiableAt.hasDerivAt using 1
  rw [Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _
    (Complex.Gamma_ne_zero_of_re_pos hz)]

private lemma normalizedGamma_half_jet : PeriodJet (normalizedGamma (1 / 2)) := by
  have hhalf : 0 < (1 / 2 : ℂ).re := by norm_num
  have hn := Complex.Gamma_ne_zero_of_re_pos hhalf
  apply PeriodJet.of_deriv (normalizedGamma_analytic (gammaDomain_re_pos hhalf))
    (shifted_digamma_jet _ (Or.inl rfl))
  · simpa only [normalizedGamma, add_zero, mul_zero, Complex.exp_zero, mul_one, div_self hn] using
      (one_mem eulerSumPeriodAlgebra)
  · have ho : IsOpen {x : ℂ | 0 < ((1 / 2 : ℂ) + x).re} :=
      isOpen_Ioi.preimage (Continuous.comp Complex.continuous_re
        (continuous_const.add continuous_id))
    have hmem : (0 : ℂ) ∈ {x : ℂ | 0 < ((1 / 2 : ℂ) + x).re} := by norm_num
    filter_upwards [ho.mem_nhds hmem] with x hx
    have hd := (gamma_deriv_at hx).comp x ((hasDerivAt_id x).const_add (1 / 2))
    have he := ((hasDerivAt_id x).const_mul (Real.eulerMascheroniConstant : ℂ)).cexp
    have H := ((hd.mul he).div_const (Complex.Gamma (1 / 2))).deriv
    simp only [Pi.mul_apply, Function.comp_apply, id_eq] at H
    unfold normalizedGamma
    rw [H]
    ring

private lemma normalizedInvGamma_one_jet : PeriodJet (normalizedInvGamma 1) := by
  let D (x : ℂ) := Complex.digamma (1 + x) + (Real.eulerMascheroniConstant : ℂ)
  have hD : PeriodJet D := shifted_digamma_jet _ (Or.inr rfl)
  have hneg := (PeriodJet.const (neg_mem (one_mem _) : (-1 : ℂ) ∈ eulerSumPeriodAlgebra)).mul hD
  apply PeriodJet.of_deriv (normalizedInvGamma_analytic 1) hneg
  · simp [normalizedInvGamma]
  · have ho : IsOpen {x : ℂ | 0 < ((1 : ℂ) + x).re} :=
      isOpen_Ioi.preimage (Continuous.comp Complex.continuous_re
        (continuous_const.add continuous_id))
    filter_upwards [ho.mem_nhds (by norm_num : (0 : ℂ) ∈ {x : ℂ | 0 < ((1 : ℂ) + x).re})]
      with x hx
    have hn := Complex.Gamma_ne_zero_of_re_pos hx
    have hd := ((gamma_deriv_at hx).comp x ((hasDerivAt_id x).const_add 1)).inv hn
    have he := ((hasDerivAt_id x).const_mul (-(Real.eulerMascheroniConstant : ℂ))).cexp
    have H := (hd.fun_mul he).deriv
    simp only [Pi.inv_apply, Function.comp_apply, id_eq] at H
    unfold normalizedInvGamma
    rw [H]
    dsimp only [D]
    field_simp
    ring

private lemma int_add_half_ne_int (d e : ℤ) : (d : ℂ) + 1 / 2 ≠ (e : ℂ) := by
  intro h
  have he := congrArg Complex.re h
  rw [Complex.add_re, Complex.intCast_re, Complex.intCast_re,
    show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at he
  have htwo : ((2 * (e - d) : ℤ) : ℝ) = 1 := by push_cast; linarith
  have hint : 2 * (e - d) = 1 := by exact_mod_cast htwo
  omega

private lemma half_mem_gammaDomain (d : ℤ) : (d : ℂ) + 1 / 2 ∈ gammaDomain := by
  intro ⟨n, hn⟩
  apply int_add_half_ne_int d (-(n : ℤ))
  simpa using hn.symm

private lemma normalizedGamma_shift (q : ℚ) (hq : q ≠ 0) :
    PeriodJet (normalizedGamma (q : ℂ)) ↔ PeriodJet (normalizedGamma ((q : ℂ) + 1)) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hne : ∀ᶠ x : ℂ in 𝓝 0, (q : ℂ) + x ≠ 0 :=
    ((continuousAt_const.add continuousAt_id).eventually_ne (by simpa using hq'))
  have hstep : normalizedGamma ((q : ℂ) + 1) =ᶠ[𝓝 0]
      fun x => ((q : ℂ) + x) * normalizedGamma (q : ℂ) x := by
    filter_upwards [hne] with x hx
    unfold normalizedGamma
    rw [show ((q : ℂ) + 1 + x) = ((q : ℂ) + x) + 1 by ring,
      Complex.Gamma_add_one _ hx, mul_assoc, mul_div_assoc]
  constructor
  · intro h
    exact ((PeriodJet.affine q).mul h).congr hstep.symm
  · intro h
    apply ((PeriodJet.affine_inv q hq).mul h).congr
    filter_upwards [hne, hstep] with x hx he
    rw [he, inv_mul_cancel_left₀ hx]

private lemma normalizedGamma_int_jet (d : ℤ) :
    PeriodJet (normalizedGamma ((d : ℂ) + 1 / 2)) := by
  have step (e : ℤ) : PeriodJet (normalizedGamma ((e : ℂ) + 1 / 2)) ↔
      PeriodJet (normalizedGamma (((e + 1 : ℤ) : ℂ) + 1 / 2)) := by
    let q : ℚ := (e : ℚ) + 1 / 2
    have hne : q ≠ 0 := by
      intro h
      have he := congrArg (fun r : ℚ => (r : ℂ)) h
      push_cast [q] at he
      exact int_add_half_ne_int e 0 (by simpa using he)
    have hq : (q : ℂ) = (e : ℂ) + 1 / 2 := by push_cast [q]; rfl
    rw [← hq, show (((e + 1 : ℤ) : ℂ) + 1 / 2) = (q : ℂ) + 1 by rw [hq]; push_cast; ring]
    exact normalizedGamma_shift q hne
  induction d using Int.induction_on with
  | zero => simpa using normalizedGamma_half_jet
  | succ n ih => exact (step n).mp ih
  | pred n ih =>
    have h := (step (-(n : ℤ) - 1)).mpr (by simpa using ih)
    simpa [sub_eq_add_neg, add_assoc] using h

private lemma normalizedInvGamma_shift (q : ℚ) :
    normalizedInvGamma (q : ℂ) =
      fun x => ((q : ℂ) + x) * normalizedInvGamma ((q : ℂ) + 1) x := by
  funext x
  unfold normalizedInvGamma
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((q : ℂ) + x),
    show (q : ℂ) + x + 1 = (q : ℂ) + 1 + x by ring, mul_assoc]

private lemma normalizedInvGamma_int_jet (d : ℤ) :
    PeriodJet (normalizedInvGamma ((d : ℂ) + 1)) := by
  induction d using Int.induction_on with
  | zero => simpa using normalizedInvGamma_one_jet
  | succ n ih =>
    let q : ℚ := (n : ℚ) + 1
    have hq : q ≠ 0 := by dsimp [q]; positivity
    have hj : PeriodJet (normalizedInvGamma (q : ℂ)) := by simpa [q] using ih
    have h : PeriodJet (normalizedInvGamma ((q : ℂ) + 1)) := by
      apply ((PeriodJet.affine_inv q hq).mul hj).congr
      have hne : ∀ᶠ x : ℂ in 𝓝 0, (q : ℂ) + x ≠ 0 :=
        ((continuousAt_const.add continuousAt_id).eventually_ne (by
          simpa using (show (q : ℂ) ≠ 0 by exact_mod_cast hq)))
      filter_upwards [hne] with x hx
      nth_rw 1 [normalizedInvGamma_shift q]
      exact inv_mul_cancel_left₀ hx _
    simpa [q] using h
  | pred n ih =>
    let q : ℚ := -(n : ℚ)
    have hj : PeriodJet (normalizedInvGamma ((q : ℂ) + 1)) := by simpa [q] using ih
    have h := ((PeriodJet.affine q).mul hj).congr
      (Filter.EventuallyEq.of_eq (normalizedInvGamma_shift q).symm)
    simpa [q] using h

private lemma betaGamma_normalized (a u v : ℂ) :
    betaGamma (a + u) (1 / 2 - v) =
      (π : ℂ) * (normalizedGamma a u * (normalizedGamma (1 / 2) (-v) *
        normalizedInvGamma (a + 1 / 2) (u - v))) := by
  let g := Complex.Gamma (1 / 2)
  have hg : g ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : g ^ 2 = (π : ℂ) := by
    dsimp only [g]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.Gamma_ofReal, Real.Gamma_one_half_eq, ← Complex.ofReal_pow,
      Real.sq_sqrt Real.pi_nonneg]
  let γ : ℂ := Real.eulerMascheroniConstant
  have he : Complex.exp (γ * u) * Complex.exp (γ * (-v)) *
      Complex.exp (-γ * (u - v)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, show γ * u + γ * (-v) + -γ * (u - v) = 0 by ring,
      Complex.exp_zero]
  have harg : a + 1 / 2 + (u - v) = a + u + (1 / 2 - v) := by ring
  simp only [betaGamma, normalizedGamma, normalizedInvGamma, harg, ← hπ]
  let A := Complex.Gamma (a + u)
  let B := Complex.Gamma (1 / 2 - v)
  let C := (Complex.Gamma (a + u + (1 / 2 - v)))⁻¹
  let E := Complex.exp (γ * u)
  let F := Complex.exp (γ * (-v))
  let H := Complex.exp (-γ * (u - v))
  change A * B * C = g ^ 2 * (A * E / g * (B * F / g * (C * H)))
  calc
    _ = A * B * C * (E * F * H) * ((g * g⁻¹) * (g * g⁻¹)) := by
      simp only [show E * F * H = 1 from he, mul_inv_cancel₀ hg, mul_one]
    _ = _ := by ring

private lemma half_beta_order_jet (d : ℤ) (k : ℕ) :
    ∃ J : ℂ → ℂ, PeriodJet J ∧
      (fun u : ℂ => ∑' n : ℕ, harmonicCoeff k n / ((n : ℂ) + (((d : ℂ) + 1 / 2) + u))) =ᶠ[𝓝 0]
        fun u => (π : ℂ) * J u := by
  let a : ℂ := (d : ℂ) + 1 / 2
  let G := normalizedGamma (1 / 2)
  let R := normalizedInvGamma (a + 1 / 2)
  have hG := normalizedGamma_half_jet
  have hR : PeriodJet R := by
    simpa only [R, a, add_assoc, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num] using
      normalizedInvGamma_int_jet d
  let c (i : ℕ) : ℂ :=
    (k.choose i : ℂ) * ((-1 : ℂ) ^ i * iteratedDeriv i G 0) * (-1) ^ (k - i)
  let J (u : ℂ) := (((k.factorial : ℂ)⁻¹ * normalizedGamma a u) *
    (∑ i ∈ range (k + 1), c i * iteratedDeriv (k - i) R u))
  have hfac : (k.factorial : ℂ)⁻¹ ∈ eulerSumPeriodAlgebra := by
    simpa only [Rat.cast_inv, Rat.cast_natCast] using rat_mem_periodAlgebra ((k.factorial : ℚ)⁻¹)
  refine ⟨J, ((PeriodJet.const hfac).mul (normalizedGamma_int_jet d)).mul
    (PeriodJet.sum _ _ (fun i _ => (PeriodJet.const ?_).mul (hR.iterated _))), ?_⟩
  · exact mul_mem (mul_mem (eulerSumPeriodAlgebra.natCast_mem _)
      (mul_mem (pow_mem (neg_mem (one_mem _)) _) (hG.mem i))) (pow_mem (neg_mem (one_mem _)) _)
  · have hU : IsOpen {u : ℂ | a + u ∈ gammaDomain} := gammaDomain_open.preimage (by fun_prop)
    filter_upwards [hU.mem_nhds (by simpa [a] using half_mem_gammaDomain d)] with u hu
    have h := coeff_eq_iteratedDeriv (beta_order_powerSeries (a + u) hu) k
    have he : (fun v : ℂ => betaGamma (a + u) (1 / 2 - v)) =
        fun v => ((π : ℂ) * normalizedGamma a u) * (G (-v) * R (u - v)) := by
      funext v
      rw [betaGamma_normalized]
      change _ = (_ * _) * (normalizedGamma (1 / 2) (-v) *
        normalizedInvGamma (a + 1 / 2) (u - v))
      ring
    have hRan (x : ℂ) : AnalyticAt ℂ R x := by
      unfold R normalizedInvGamma
      exact ((Complex.differentiable_one_div_Gamma.analyticAt _).comp
        (analyticAt_const.add analyticAt_id)).mul (by fun_prop)
    have hGn : AnalyticAt ℂ (fun v : ℂ => G (-v)) 0 :=
      (by simpa only [neg_zero, G] using hG.analytic : AnalyticAt ℂ G (-0)).comp analyticAt_id.neg
    have hRn : AnalyticAt ℂ (fun v : ℂ => R (u - v)) 0 :=
      (by simpa using hRan u : AnalyticAt ℂ R (u - 0)).comp (analyticAt_const.sub analyticAt_id)
    rw [he, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_mul hGn.contDiffAt hRn.contDiffAt] at h
    simp only [iteratedDeriv_comp_neg, iteratedDeriv_comp_const_sub, neg_zero,
      sub_zero, smul_eq_mul] at h
    change (∑' n : ℕ, harmonicCoeff k n / ((n : ℂ) + (a + u))) = (π : ℂ) * J u
    dsimp only [J]
    rw [h]
    simp only [Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    dsimp only [c]
    ring

private lemma half_poles (k p : ℕ) (hp : 0 < p) (d : ℤ) :
    (fun n : ℕ => harmonicCoeff k n / ((n : ℂ) + ((d : ℂ) + 1 / 2)) ^ p) ∈ periodSeries := by
  let a : ℂ := (d : ℂ) + 1 / 2
  have ha := half_mem_gammaDomain d
  have hb : Summable (fun n : ℕ => ‖harmonicCoeff k n‖ / ((n : ℝ) + 1)) := by
    have h := (integer_pole k 1 (by omega)).1.norm
    refine h.congr (fun n => ?_)
    push_cast
    rw [norm_div, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity)]
  have hs : Summable (fun n : ℕ => harmonicCoeff k n / ((n : ℂ) + a) ^ p) := by
    refine (resolvent_norm_summable _ hb a).of_norm_bounded_eventually_nat ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (‖a‖ + 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hle := norm_sub_norm_le (n : ℂ) (-a)
    rw [norm_neg, sub_neg_eq_add, Complex.norm_natCast] at hle
    have hge : 1 ≤ ‖(n : ℂ) + a‖ := by linarith
    rw [norm_div, norm_pow]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by linarith)
    simpa only [pow_one] using pow_le_pow_right₀ hge hp
  refine ⟨hs, (mem_periodSpace _).mpr ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨J, hJ, he⟩ := half_beta_order_jet d k
  have hd := he.iteratedDeriv_eq j
  rw [iteratedDeriv_comp_const_add j
    (fun z : ℂ => ∑' n : ℕ, harmonicCoeff k n / ((n : ℂ) + z)) a] at hd
  simp only [add_zero, iteratedDeriv_const_mul_field] at hd
  have hcoeff := coeff_eq_iteratedDeriv (resolvent_powerSeries _ hb a ha) j
  have hfactor : (j.factorial : ℂ)⁻¹ ∈ eulerSumPeriodAlgebra := by
    simpa only [Rat.cast_inv, Rat.cast_natCast] using rat_mem_periodAlgebra ((j.factorial : ℚ)⁻¹)
  have hz : (-1 : ℂ) ^ j ∈ eulerSumPeriodAlgebra := pow_mem (neg_mem (one_mem _)) _
  refine ⟨0, (-1 : ℂ) ^ j * (iteratedDeriv j J 0 * (j.factorial : ℂ)⁻¹),
    mul_mem hz (mul_mem (hJ.mem j) hfactor), ?_⟩
  simp_rw [mul_div_assoc, tsum_mul_left] at hcoeff
  rw [hd, div_eq_mul_inv] at hcoeff
  have hzsq : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  push_cast
  have hval : (∑' n : ℕ, harmonicCoeff k n / ((n : ℂ) + a) ^ (j + 1)) =
      (-1 : ℂ) ^ j * ((π : ℂ) * iteratedDeriv j J 0 * (j.factorial : ℂ)⁻¹) := by
    rw [← hcoeff, ← mul_assoc, hzsq, one_mul]
  simpa only [a, Rat.cast_zero, zero_add, mul_left_comm, mul_assoc] using hval

end Helpers

/-- **Central binomial odd harmonic sums over $\binom{n+m}{m}$ at half-integer shifts.** Let
$O_n(k)$ denote the depth-$k$ odd harmonic number and let
$A = \mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \ldots] \subseteq \mathbb{C}$ be the Euler sum
period algebra. For integers $k \ge 0$, $p \ge 1$, $m \ge 1$ and $d$, put $a = d + 1/2$. Then the
series
$$\sum_{n \ge 0} \frac{\binom{2n}{n} O_n(k)}{4^n \binom{n+m}{m} (n + a)^p}$$
converges, and its sum equals $q + \pi x$ for some rational number $q$ and some $x \in A$.

The terms with $n < k$ vanish, since $O_n(k) = 0$ for $n < k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 7, third part (`integers-2026-A81-cor-7`). -/
public theorem centralBinom_oddMultipleHarmonic_div_choose_half_sum_mem
    (k p m : ℕ) (hp : 0 < p) (hm : 0 < m) (d : ℤ) :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
        (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + (d + 1 / 2)) ^ p)) ∧
      ∃ q : ℚ, ∃ x ∈ eulerSumPeriodAlgebra,
        ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + (d + 1 / 2)) ^ p) : ℝ) : ℂ) =
          q + π * x
    := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let a : ℚ := (d : ℚ) + 1 / 2
  have hac : (a : ℂ) = (d : ℂ) + 1 / 2 := by push_cast [a]; rfl
  have ha (n : ℕ) : (a : ℂ) ≠ (n : ℂ) := by
    rw [hac]
    exact_mod_cast int_add_half_ne_int d (n : ℤ)
  have hn (n : ℕ) : (n : ℂ) + (a : ℂ) ≠ 0 := by
    rw [hac]
    exact (mem_gammaDomain _).mp (half_mem_gammaDomain d) n
  have hw := weighted_half_poles k a ha hn (fun j hj => by rw [hac]; exact half_poles k j hj d)
    (m + 1) p hp
  let f (n : ℕ) : ℝ := ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
    (4 ^ n * ((n + (m + 1)).choose (m + 1) : ℝ) * ((n : ℝ) + (d + 1 / 2)) ^ p)
  have he (n : ℕ) : weightedCoeff k (m + 1) n / ((n : ℂ) + (a : ℂ)) ^ p = (f n : ℂ) := by
    rw [weightedCoeff, harmonicCoeff_real, hac]
    dsimp only [f]
    push_cast
    rw [div_div, div_div, mul_assoc]
  change Summable f ∧ ∃ q : ℚ, ∃ x ∈ eulerSumPeriodAlgebra, (↑(∑' n, f n) : ℂ) = q + π * x
  have hs : Summable (fun n => (f n : ℂ)) := hw.1.congr he
  refine ⟨Complex.summable_ofReal.mp hs, (mem_periodSpace _).mp ?_⟩
  rw [Complex.ofReal_tsum]
  exact (tsum_congr he).symm ▸ hw.2

end

end MetaMathlibExt
