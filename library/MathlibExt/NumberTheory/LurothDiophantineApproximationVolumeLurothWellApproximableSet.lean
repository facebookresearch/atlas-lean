/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import MathlibExt.NumberTheory.LurothDiophantineApproximation
public import MathlibExt.NumberTheory.LurothDiophantineApproximationRpowLimsup
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.LurothBorelBernstein

/-! # The Tan–Zhou theorem for Lüroth expansions

`MetaMathlibExt.volume_lurothWellApproximableSet` gives the Lebesgue measure of the Lüroth
well approximable set by a convergence test. The proof uses the tail of the product of
two consecutive digits, exponential bounds for the denominators, and condensation.
-/

namespace MetaMathlibExt

open Filter MeasureTheory
open scoped ENNReal

@[expose] public section

section Helpers

open Set ProbabilityTheory
open scoped BigOperators Topology

private abbrev unitInterval : Set ℝ := Ioc 0 1

private noncomputable abbrev μ : Measure ℝ := volume.restrict unitInterval

private noncomputable def logWeight (x : ℝ) : ℝ :=
  x * (1 - Real.log x)

private theorem logWeight_nonneg {x : ℝ} (hx : 0 < x) (h₁ : x ≤ 1) :
    0 ≤ logWeight x :=
  mul_nonneg hx.le (by linarith [Real.log_nonpos hx.le h₁])

private theorem logWeight_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    logWeight x ≤ logWeight y := by
  have hy₀ := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy₀ hx)
  rw [Real.log_div hy₀.ne' hx.ne'] at h
  have hb := mul_le_mul_of_nonneg_left h hx.le
  have he : x * (y / x - 1) = y - x := by
    rw [mul_sub, mul_one, mul_comm x, div_mul_cancel₀ _ hx.ne']
  rw [he] at hb
  have hc := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy)
    (Real.log_nonpos hy₀.le hy)
  unfold logWeight
  nlinarith only [hb, hc]

private theorem summable_logWeight_iff (ψ : ℕ → ℝ) (hψ0 : ∀ q, 0 < ψ q)
    (hψ1 : ∀ q, ψ q ≤ 1) (hψne : ∃ q, ψ q < 1) (hψ : Antitone ψ) :
    Summable (fun q : ℕ => logWeight (ψ q) / q) ↔
      Summable (fun q : ℕ => -ψ q * Real.log (ψ q) / q) := by
  have hnonneg (q : ℕ) : 0 ≤ -ψ q * Real.log (ψ q) / q :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hψ0 q).le)
      (Real.log_nonpos (hψ0 q).le (hψ1 q))) (Nat.cast_nonneg _)
  constructor
  · intro h
    refine h.of_norm_bounded fun q => ?_
    rw [Real.norm_of_nonneg (hnonneg q)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold logWeight
    linarith only [(hψ0 q).le]
  · intro h
    obtain ⟨N, hN⟩ := hψne
    let a := -Real.log (ψ N)
    have ha : 0 < a := neg_pos.mpr (Real.log_neg (hψ0 N) hN)
    apply (h.mul_left (1 + a⁻¹)).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with q hq
    have hl : a ≤ -Real.log (ψ q) := neg_le_neg (Real.log_le_log (hψ0 q) (hψ hq))
    have hb : 1 ≤ a⁻¹ * -Real.log (ψ q) := by
      simpa [ha.ne'] using mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr ha.le)
    rw [Real.norm_of_nonneg (div_nonneg (logWeight_nonneg (hψ0 q) (hψ1 q)) (Nat.cast_nonneg _)),
      ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have he := mul_le_mul_of_nonneg_left (add_le_add_left hb (-Real.log (ψ q))) (hψ0 q).le
    unfold logWeight
    nlinarith only [he]

private theorem summable_geometric_logWeight_iff (ψ : ℕ → ℝ)
    (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1) (hψ : Antitone ψ) {b : ℕ} (hb : 1 < b) :
    Summable (fun n : ℕ => logWeight (ψ (b ^ n))) ↔
      Summable (fun q : ℕ => logWeight (ψ q) / q) := by
  have hb₀ : 0 < b := by omega
  let f (q : ℕ) := logWeight (ψ q) / (q : ℝ)
  have hf₀ (q : ℕ) : 0 ≤ f q :=
    div_nonneg (logWeight_nonneg (hψ0 q) (hψ1 q)) (Nat.cast_nonneg _)
  have hf : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    exact div_le_div₀ (logWeight_nonneg (hψ0 m) (hψ1 m))
      (logWeight_mono (hψ0 n) (hψ hmn) (hψ1 m)) (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)
  have hdiff (n : ℕ) : b ^ (n + 1) - b ^ n = b * b ^ n - b ^ n := by
    rw [pow_succ']
  have hstep (n : ℕ) : b ^ (n + 1) - b ^ n = (b - 1) * b ^ n := by
    rw [hdiff, Nat.sub_mul, one_mul]
  have hcond := summable_schlomilch_iff_of_nonneg (u := fun n => b ^ n)
    hf₀ hf (pow_pos hb₀) (pow_right_strictMono₀ hb) hb₀.ne' (C := b)
    (by
      intro n
      change b ^ (n + 2) - b ^ (n + 1) ≤ _
      rw [hstep, hstep, pow_succ']
      simp [mul_left_comm])
  have he (n : ℕ) : ((b ^ (n + 1) : ℕ) - (b ^ n : ℕ) : ℝ) * f (b ^ n) =
      ((b : ℝ) - 1) * logWeight (ψ (b ^ n)) := by
    have hbpos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
    simp only [f, pow_succ', Nat.cast_mul, Nat.cast_pow]
    field_simp [hbpos.ne']
  change Summable _ ↔ Summable f
  simp_rw [he] at hcond
  have hb' : (b : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hb.ne')
  exact (summable_mul_left_iff hb').symm.trans hcond

private theorem digit_ge_two {x : ℝ} (hx : x ∈ unitInterval) (n : ℕ) :
    2 ≤ lurothDigitSeq x n := by
  obtain ⟨hl, hu⟩ := lurothConvergent_lt_le x hx n
  have hp := one_div_pos.mp (hl.trans_le hu)
  have hd : (1 : ℝ) < lurothDigitSeq x n :=
    sub_pos.mp (pos_of_mul_pos_left hp (Nat.cast_nonneg _))
  exact_mod_cast hd

private theorem pow_le_denominator {x : ℝ} (hx : x ∈ unitInterval) (n : ℕ) :
    2 ^ n ≤ lurothDenominator (lurothDigitSeq x) n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Nat.succ_le_of_lt
      (exists_not_antitone_dimH_lurothWellApproximableSet_eq_zero.denominator_pos hx 0)
  | succ n ih =>
    rw [pow_succ, lurothDenominator_succ]
    calc
      _ ≤ lurothDenominator (lurothDigitSeq x) n * 1 * 2 := by simpa using Nat.mul_le_mul_right 2 ih
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by have := digit_ge_two hx n; omega))
        (digit_ge_two hx (n + 1))

private noncomputable def pairProduct (d : Fin 2 → ℕ) : ℝ :=
  ((d 0 : ℝ) - 1) * ((d 1 : ℝ) - 1)

private theorem approximation_bounds {x : ℝ} (hx : x ∈ unitInterval) (n : ℕ) :
    let d := lurothDigitSeq x
    let q := lurothDenominator d n
    let p := pairProduct (fun i => d (n + i))
    let e := |x - lurothConvergent d n| * q
    0 < p ∧ (2 * p)⁻¹ < e ∧ e ≤ p⁻¹ := by
  dsimp only
  let d := lurothDigitSeq x
  let q : ℝ := lurothDenominator d n
  let a : ℝ := d n - 1
  let b : ℝ := d (n + 1)
  have ha : 0 < a := by
    have h : (2 : ℝ) ≤ d n := by exact_mod_cast digit_ge_two hx n
    dsimp [a]
    linarith
  have hb : 2 ≤ b := by
    dsimp only [b, d]
    exact_mod_cast digit_ge_two hx (n + 1)
  have hb₀ : 0 < b := by linarith
  have hb₁ : 0 < b - 1 := by linarith
  have hq : 0 < q := by
    dsimp only [q, d]
    exact_mod_cast exists_not_antitone_dimH_lurothWellApproximableSet_eq_zero.denominator_pos hx n
  have hd : 1 ≤ d n := (by decide : 1 ≤ 2).trans (digit_ge_two hx n)
  have hq' : (lurothDenominator d (n + 1) : ℝ) = q * a * b := by
    rw [lurothDenominator_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
  have hc : (lurothConvergent d (n + 1) : ℝ) = (lurothConvergent d n : ℝ) + 1 / (q * a * b) := by
    simp only [lurothConvergent_succ, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
      hq']
  rw [abs_of_pos (lurothConvergent_lt_le x hx n).1]
  simp only [pairProduct, Fin.val_zero, Fin.val_one, Nat.add_zero]
  change 0 < a * (b - 1) ∧ (2 * (a * (b - 1)))⁻¹ < (x - _) * q ∧
    (x - _) * q ≤ (a * (b - 1))⁻¹
  obtain ⟨hl, hu⟩ := lurothConvergent_lt_le x hx (n + 1)
  change 0 < x - (lurothConvergent d (n + 1) : ℝ) at hl
  change x - (lurothConvergent d (n + 1) : ℝ) ≤
    1 / ((b - 1) * (lurothDenominator d (n + 1) : ℝ)) at hu
  rw [hc] at hl hu
  rw [hq'] at hu
  refine ⟨mul_pos ha hb₁, ?_, ?_⟩
  · calc
      (2 * (a * (b - 1)))⁻¹ ≤ (a * b)⁻¹ := inv_anti₀ (mul_pos ha hb₀)
        (by nlinarith only [mul_le_mul_of_nonneg_left hb ha.le])
      _ = (1 / (q * a * b)) * q := by field_simp
      _ < _ := mul_lt_mul_of_pos_right (by linarith only [hl]) hq
  · calc
      _ ≤ (1 / ((b - 1) * (q * a * b)) + 1 / (q * a * b)) * q :=
        mul_le_mul_of_nonneg_right (by linarith only [hu]) hq.le
      _ = _ := by field_simp [ha.ne', hb₀.ne', hb₁.ne', hq.ne']; ring

private theorem integrable_log_digit {ν : Measure ℕ}
    (hν : ∀ d : ℕ, ν {d} = if 2 ≤ d then ENNReal.ofReal (1 / ((d : ℝ) * ((d : ℝ) - 1))) else 0) :
    Integrable (fun d : ℕ => Real.log (d : ℝ)) ν := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have hs : Summable (fun d : ℕ => 4 * (d : ℝ) ^ (-3 / 2 : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 4
  refine (tsum_le_tsum fun d => ?_).trans_lt hs.tsum_ofReal_lt_top
  rw [hν]
  split_ifs with hd
  · rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd₀ : (0 : ℝ) < d := by linarith
    calc
      _ ≤ (((d : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2)) * (1 / ((d : ℝ) * ((d : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_right
          (by rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
              exact Real.log_natCast_le_rpow_div d (by norm_num))
          (one_div_nonneg.mpr (mul_nonneg hd₀.le (by linarith)))
      _ ≤ ((d : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) * (1 / (((d : ℝ) ^ 2) / 2)) := by
        gcongr
        nlinarith only [mul_le_mul_of_nonneg_right hd₂ hd₀.le]
      _ = _ := by
        have hpow := Real.rpow_sub hd₀ (1 / 2 : ℝ) 2
        rw [show (1 / 2 : ℝ) - 2 = -3 / 2 by norm_num, Real.rpow_two] at hpow
        rw [hpow]
        ring
  · simp

private theorem ae_denominator_le_pow :
    ∃ B : ℕ, 1 < B ∧ ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      lurothDenominator (lurothDigitSeq x) n ≤ B ^ n := by
  obtain ⟨ν, hprob, hν, hseq⟩ :=
    volume_lurothConsecutiveDigits_zero_one_integral.measurePreserving_digitSeq
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let X (i : ℕ) (d : ℕ → ℕ) := Real.log (d i : ℝ)
  have hmp (i : ℕ) : MeasurePreserving (fun d : ℕ → ℕ => d i) P ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
  have hmeas : Measurable (fun d : ℕ => Real.log (d : ℝ)) := Measurable.of_discrete
  have hint : Integrable (X 0) P := (hmp 0).integrable_comp_of_integrable (integrable_log_digit hν)
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (d : ℕ) => Real.log (d : ℝ)) (fun _ => hmeas)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) P P := by
    have heq (j : ℕ) : P.map (X j) = ν.map (fun d : ℕ => Real.log (d : ℝ)) := by
      change P.map ((fun d : ℕ => Real.log (d : ℝ)) ∘ (fun d : ℕ → ℕ => d j)) = _
      rw [← Measure.map_map hmeas (hmp j).measurable, (hmp j).map_eq]
    exact ⟨(hmeas.comp (hmp i).measurable).aemeasurable,
      (hmeas.comp (hmp 0).measurable).aemeasurable, (heq i).trans (heq 0).symm⟩
  let C := max 1 (∫ d, X 0 d ∂P) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : ∫ d, X 0 d ∂P < C := by
    dsimp only [C]
    have := le_max_right (1 : ℝ) (∫ d, X 0 d ∂P)
    linarith
  obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp (4 * C))
  have hB₀ : (1 : ℝ) < B :=
    (Real.one_lt_exp_iff.mpr (by positivity)).trans hB
  refine ⟨B, by exact_mod_cast hB₀, ?_⟩
  have hlaw := hseq.quasiMeasurePreserving.ae
    (strong_law_ae_real X hint (fun _ _ hij => hind.indepFun hij) hid)
  filter_upwards [hlaw, ae_restrict_mem measurableSet_Ioc] with x hx hxu
  have he := hx.eventually_lt_const hbound
  have he' : ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range (n + 1), X i (lurothDigitSeq x)) / ((n + 1 : ℕ) : ℝ) < C :=
    (tendsto_atTop_mono Nat.le_succ tendsto_id).eventually he
  filter_upwards [he', eventually_ge_atTop 1] with n hn hn₁
  let d := lurothDigitSeq x
  have hd (i : ℕ) : (0 : ℝ) < d i := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (digit_ge_two hxu i))
  have hq : (0 : ℝ) < lurothDenominator d n := by
    exact_mod_cast exists_not_antitone_dimH_lurothWellApproximableSet_eq_zero.denominator_pos hxu n
  have hmul : (lurothDenominator d n : ℝ) ≤ ∏ i ∈ Finset.range (n + 1), (d i : ℝ) ^ 2 := by
    rw [Finset.prod_range_succ, lurothDenominator, Nat.cast_mul, Nat.cast_prod, mul_comm]
    gcongr with i
    · rw [Nat.cast_mul, pow_two]
      gcongr
      exact_mod_cast Nat.sub_le (d i) 1
    · have hi : (2 : ℝ) ≤ d n := by exact_mod_cast digit_ge_two hxu n
      nlinarith only [mul_nonneg (hd n).le (show 0 ≤ (d n : ℝ) - 1 by linarith)]
  have hlogs := Real.log_le_log hq hmul
  rw [Real.log_prod (fun i _ => pow_ne_zero 2 (hd i).ne')] at hlogs
  simp_rw [Real.log_pow, Nat.cast_ofNat, ← Finset.mul_sum] at hlogs
  have hs : (∑ i ∈ Finset.range (n + 1), Real.log (d i : ℝ)) < C * ((n : ℝ) + 1) := by
    have hn' := (div_lt_iff₀ (by positivity)).mp hn
    simpa only [X, d, Nat.cast_add, Nat.cast_one] using hn'
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hlogB := Real.log_lt_log (Real.exp_pos _) hB
  rw [Real.log_exp] at hlogB
  have hcast : (lurothDenominator d n : ℝ) ≤ (B : ℝ) ^ n := by
    apply (Real.log_le_log_iff hq (by positivity)).mp
    rw [Real.log_pow]
    nlinarith only [hlogs, hs, mul_nonneg hC.le (sub_nonneg.mpr hnreal),
      mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hlogB.le)]
  exact_mod_cast hcast

private noncomputable def digitWeight (k : ℕ) : ℝ :=
  ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹

private theorem digitWeight_nonneg (k : ℕ) : 0 ≤ digitWeight k := by
  unfold digitWeight
  exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))

private theorem digitWeight_tail (m : ℕ) :
    (∑' k : ℕ, ENNReal.ofReal (digitWeight (k + m))) = ENNReal.ofReal (((m : ℝ) + 1)⁻¹) := by
  have hsum : HasSum (fun k : ℕ => digitWeight (k + m)) (((m : ℝ) + 1)⁻¹) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => digitWeight_nonneg (k + m)) _).mpr
    have he (n : ℕ) : (∑ k ∈ Finset.range n, digitWeight (k + m)) =
        ((m : ℝ) + 1)⁻¹ - ((n : ℝ) + (m : ℝ) + 1)⁻¹ := by
      have hstep (k : ℕ) : digitWeight (k + m) =
          ((k : ℝ) + (m : ℝ) + 1)⁻¹ - (((k + 1 : ℕ) : ℝ) + (m : ℝ) + 1)⁻¹ := by
        simp only [digitWeight, Nat.cast_add, Nat.cast_one]
        ring_nf
      simp only [hstep, Finset.sum_range_sub', Nat.cast_zero, zero_add]
    simp_rw [he]
    have hlim : Tendsto (fun n : ℕ => 1 / (((n + m : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat m).2 tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Nat.cast_add, one_div, sub_zero] using tendsto_const_nhds.sub hlim
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => digitWeight_nonneg (k + m)) hsum.summable,
    hsum.tsum_eq]

private theorem tsum_shift_two (f : ℕ → ℝ≥0∞) (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    (∑' k, f k) = ∑' k : ℕ, f (k + 2) := by
  rw [tsum_eq_zero_add' CompleteLattice.summable, h₀, zero_add,
    tsum_eq_zero_add' CompleteLattice.summable, h₁, zero_add]

private theorem digit_mass_shift {ν : Measure ℕ}
    (hν : ∀ d : ℕ, ν {d} = if 2 ≤ d then ENNReal.ofReal (1 / ((d : ℝ) * ((d : ℝ) - 1))) else 0)
    (k : ℕ) : ν {k + 2} = ENNReal.ofReal (digitWeight k) := by
  rw [hν, ite_eq_left (by omega)]
  congr 1
  simp only [digitWeight, Nat.cast_add, Nat.cast_ofNat]
  have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [show (k : ℝ) + 2 - 1 = (k : ℝ) + 1 by ring]
  field_simp
  ring

private theorem tsum_split_nat (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' k, f k) = (∑ k ∈ Finset.range m, f k) + ∑' k, f (k + m) := by
  have h : HasSum (fun k : ℕ => f (k + m)) (∑' k : ℕ, f (k + m)) :=
    CompleteLattice.summable.hasSum
  exact h.sum_range_add.tsum_eq

open scoped Classical in
private theorem tsum_digit_tail {u : ℝ} (hu : 0 < u) :
    (∑' k : ℕ, if u ≤ (k : ℝ) + 1 then ENNReal.ofReal (digitWeight k) else 0) =
      ENNReal.ofReal ((⌈u⌉₊ : ℝ)⁻¹) := by
  let m := ⌈u⌉₊ - 1
  have hm : m + 1 = ⌈u⌉₊ := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hu))
  have hiff (k : ℕ) : u ≤ (k : ℝ) + 1 ↔ m ≤ k := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.ceil_le, ← hm]
    omega
  let f (k : ℕ) := if m ≤ k then ENNReal.ofReal (digitWeight k) else 0
  have hzero : ∑ k ∈ Finset.range m, f k = 0 :=
    Finset.sum_eq_zero fun k hk => ite_eq_right (not_le.mpr (Finset.mem_range.mp hk))
  have htail (k : ℕ) : f (k + m) = ENNReal.ofReal (digitWeight (k + m)) :=
    ite_eq_left (Nat.le_add_left m k)
  calc
    _ = ∑' k, f k := by simp only [f, hiff]
    _ = (∑ k ∈ Finset.range m, f k) + ∑' k, f (k + m) := tsum_split_nat f m
    _ = _ := by rw [hzero, zero_add, tsum_congr htail, digitWeight_tail, ← hm,
      Nat.cast_add, Nat.cast_one]

private noncomputable def pairTail (t : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (digitWeight k) *
    ENNReal.ofReal ((⌈t / ((k : ℝ) + 1)⌉₊ : ℝ)⁻¹)

open scoped Classical in
private theorem pair_mass {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ∀ d : ℕ, ν {d} = if 2 ≤ d then ENNReal.ofReal (1 / ((d : ℝ) * ((d : ℝ) - 1))) else 0)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin 2 => ν) {a | t ≤ pairProduct a} = pairTail t := by
  let S : Set (Fin 2 → ℕ) := {d | t ≤ pairProduct d}
  let F (a b : ℕ) : ℝ≥0∞ :=
    if t ≤ ((a : ℝ) - 1) * ((b : ℝ) - 1) then ν {a} * ν {b} else 0
  change (Measure.pi fun _ : Fin 2 => ν) S = _
  rw [← Measure.tsum_indicator_apply_singleton _ S MeasurableSet.of_discrete,
    ← (finTwoArrowEquiv ℕ).symm.tsum_eq, tsum_prod']
  have hF (a b : ℕ) : S.indicator (fun d => (Measure.pi fun _ : Fin 2 => ν) {d})
      ((finTwoArrowEquiv ℕ).symm (a, b)) = F a b := by
    simp [S, F, pairProduct, Set.indicator_apply, Measure.pi_singleton, Fin.prod_univ_two,
      finTwoArrowEquiv]
  simp_rw [hF]
  rw [tsum_shift_two (fun a => ∑' b, F a b)
    (by simp [F, hν (0 : ℕ)]) (by simp [F, hν (1 : ℕ)])]
  apply tsum_congr
  intro k
  rw [tsum_shift_two (F (k + 2)) (by simp [F, hν (0 : ℕ)]) (by simp [F, hν (1 : ℕ)])]
  have ha : 0 < (k : ℝ) + 1 := by positivity
  have he (j : ℕ) : F (k + 2) (j + 2) = ENNReal.ofReal (digitWeight k) *
      (if t / ((k : ℝ) + 1) ≤ (j : ℝ) + 1 then ENNReal.ofReal (digitWeight j) else 0) := by
    simp only [F, Nat.cast_add, Nat.cast_ofNat, digit_mass_shift hν,
      show ∀ r : ℝ, r + 2 - 1 = r + 1 from fun r => by ring, div_le_iff₀ ha,
      mul_comm ((j : ℝ) + 1), mul_ite, mul_zero]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, tsum_digit_tail (div_pos ht ha)]

private theorem pairTail_bounds {t : ℝ} (ht : 1 ≤ t) :
    ENNReal.ofReal ((1 + Real.log t) / (4 * t)) ≤ pairTail t ∧
      pairTail t ≤ ENNReal.ofReal (2 * (1 + Real.log t) / t) := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  let N := ⌊t⌋₊
  let f (k : ℕ) : ℝ := digitWeight k * (⌈t / ((k : ℝ) + 1)⌉₊ : ℝ)⁻¹
  have hf (k : ℕ) : 0 ≤ f k := mul_nonneg (digitWeight_nonneg k) (by positivity)
  have hfloor : (N : ℝ) ≤ t := Nat.floor_le ht₀.le
  have hnext : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
  have hr (k : ℕ) : digitWeight k * ((k : ℝ) + 1) = ((k : ℝ) + 2)⁻¹ := by
    unfold digitWeight
    field_simp
    ring
  have htail (k : ℕ) : f (k + N) = digitWeight (k + N) := by
    have hs : 0 < t / (((k + N : ℕ) : ℝ) + 1) := by positivity
    have hle : t / (((k + N : ℕ) : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      exact hnext.le.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    have hc : ⌈t / (((k + N : ℕ) : ℝ) + 1)⌉₊ = 1 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by simpa using hle)
      · exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hs)
    dsimp only [f]
    rw [hc, Nat.cast_one, inv_one, mul_one]
  have he : pairTail t = ENNReal.ofReal ((∑ k ∈ Finset.range N, f k) + ((N : ℝ) + 1)⁻¹) := by
    unfold pairTail
    simp_rw [← ENNReal.ofReal_mul (digitWeight_nonneg _)]
    change (∑' k, ENNReal.ofReal (f k)) = _
    rw [tsum_split_nat (fun k => ENNReal.ofReal (f k)) N]
    simp_rw [htail]
    rw [digitWeight_tail, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hf k),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => hf k) (by positivity)]
  have hterm (k : ℕ) (hk : k ∈ Finset.range N) :
      ((k : ℝ) + 1)⁻¹ / (4 * t) ≤ f k ∧ f k ≤ ((k : ℝ) + 1)⁻¹ / t := by
    have ha : 0 < (k : ℝ) + 1 := by positivity
    have hb : 0 < (k : ℝ) + 2 := by positivity
    have hk' : (k : ℝ) + 1 ≤ t := by
      have hkn : (k : ℝ) + 1 ≤ N := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      exact hkn.trans hfloor
    let u := t / ((k : ℝ) + 1)
    have hu : 0 < u := div_pos ht₀ ha
    have hu₁ : 1 ≤ u := (le_div_iff₀ ha).2 (by simpa using hk')
    have hceil : u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
    have hceil₂ : (⌈u⌉₊ : ℝ) ≤ 2 * u := by linarith [Nat.ceil_lt_add_one hu.le]
    have heq : digitWeight k * u⁻¹ = ((k : ℝ) + 2)⁻¹ / t := by
      rw [inv_div, mul_div_assoc', hr]
    change _ ≤ digitWeight k * (⌈u⌉₊ : ℝ)⁻¹ ∧ digitWeight k * (⌈u⌉₊ : ℝ)⁻¹ ≤ _
    constructor
    · calc
        _ ≤ ((k : ℝ) + 2)⁻¹ / (2 * t) := by
          have hlow := inv_anti₀ hb (show (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) by
            linarith [Nat.cast_nonneg (α := ℝ) k])
          rw [mul_inv_rev] at hlow
          convert div_le_div_of_nonneg_right hlow (show 0 ≤ 2 * t by positivity) using 1
          ring
        _ = digitWeight k * (2 * u)⁻¹ := by rw [mul_inv_rev, ← mul_assoc, heq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (hu.trans_le hceil) hceil₂)
          (digitWeight_nonneg k)
    · calc
        _ ≤ digitWeight k * u⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hu hceil) (digitWeight_nonneg k)
        _ = _ := heq
        _ ≤ _ := div_le_div_of_nonneg_right (inv_anti₀ ha (by linarith)) ht₀.le
  have hh : (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) = (harmonic N : ℝ) := by
    simp [harmonic, Rat.cast_sum, Rat.cast_inv]
  have hlow := Finset.sum_le_sum (fun k hk => (hterm k hk).1)
  have hupp := Finset.sum_le_sum (fun k hk => (hterm k hk).2)
  rw [← Finset.sum_div, hh] at hlow hupp
  rw [he]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
  · have h₁ := div_le_div_of_nonneg_right (log_le_harmonic_floor t ht₀.le)
      (show 0 ≤ 4 * t by positivity)
    have h₂ : (4 * t)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    rw [add_div, one_div]
    linarith only [hlow, h₁, h₂]
  · have h₁ := div_le_div_of_nonneg_right (harmonic_floor_le_one_add_log t ht) ht₀.le
    have h₂ := inv_anti₀ ht₀ hnext.le
    have h₃ := div_nonneg (Real.log_nonneg ht) ht₀.le
    rw [mul_add, add_div, mul_one]
    simp only [div_eq_mul_inv, add_mul] at hupp h₁ h₃ ⊢
    linarith only [hupp, h₁, h₂, h₃]

private def pairLimsup (v : ℕ → ℝ) : Set ℝ :=
  {x ∈ unitInterval | ∃ᶠ n in atTop, (v n)⁻¹ ≤ pairProduct (fun i => lurothDigitSeq x (n + i))}

open scoped Classical in
private theorem volume_pairLimsup (v : ℕ → ℝ) (hv₀ : ∀ n, 0 < v n) (hv₁ : ∀ n, v n ≤ 1) :
    (Summable (fun n => logWeight (v n)) → volume (pairLimsup v) = 0) ∧
      (¬ Summable (fun n => logWeight (v n)) → volume (pairLimsup v) = 1) := by
  obtain ⟨ν, hprob, hν, _⟩ :=
    volume_lurothConsecutiveDigits_zero_one_integral.measurePreserving_digitSeq
  have law := volume_lurothConsecutiveDigits_zero_one pairProduct (fun n => (v n)⁻¹)
  let H (t : ℝ) : ℝ≥0∞ := ∑' d : Fin 2 → ℕ,
    if (∀ i, 2 ≤ d i) ∧ t ≤ pairProduct d then
      ∏ i, ENNReal.ofReal (1 / ((d i : ℝ) * ((d i : ℝ) - 1))) else 0
  change ((∑' n, H (v n)⁻¹) < ∞ → volume (pairLimsup v) = 0) ∧
    ((∑' n, H (v n)⁻¹) = ∞ → volume (pairLimsup v) = 1) at law
  have hmass (t : ℝ) (ht : 0 < t) : H t = pairTail t := by
    rw [← pair_mass hν ht, lurothDigitPi_apply hν]
    simpa only [H, Set.indicator_apply, Set.mem_ofPred_eq] using
      (tsum_subtype {d : Fin 2 → ℕ | (∀ i, 2 ≤ d i) ∧ d ∈ {a | t ≤ pairProduct a}}
        (fun d => ∏ i, ENNReal.ofReal (1 / ((d i : ℝ) * ((d i : ℝ) - 1))))).symm
  have hbound (n : ℕ) : ENNReal.ofReal ((1 / 4) * logWeight (v n)) ≤ H (v n)⁻¹ ∧
      H (v n)⁻¹ ≤ ENNReal.ofReal (2 * logWeight (v n)) := by
    have hb := pairTail_bounds (one_le_inv₀ (hv₀ n) |>.mpr (hv₁ n))
    rw [hmass _ (inv_pos.mpr (hv₀ n))]
    convert hb using 2 <;> congr 1 <;>
      rw [Real.log_inv, logWeight] <;> field_simp [(hv₀ n).ne'] <;> ring
  constructor
  · intro h
    exact law.1 ((tsum_le_tsum fun n => (hbound n).2).trans_lt (h.mul_left 2).tsum_ofReal_lt_top)
  · intro h
    apply law.2
    by_contra hfinite
    apply h
    have hn : (∑' n, ENNReal.ofReal ((1 / 4) * logWeight (v n))) ≠ ∞ :=
      ne_top_of_le_ne_top hfinite (tsum_le_tsum fun n => (hbound n).1)
    have hs := (ENNReal.hasSum_toReal hn).summable
    have hreal (n : ℕ) : (ENNReal.ofReal ((1 / 4) * logWeight (v n))).toReal =
        (1 / 4) * logWeight (v n) :=
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (logWeight_nonneg (hv₀ n) (hv₁ n)))
    simp_rw [hreal] at hs
    exact (summable_mul_left_iff (by norm_num : (1 / 4 : ℝ) ≠ 0)).mp hs

private theorem logWeight_min_double_le {a : ℝ} (ha : 0 < a) (h₁ : a ≤ 1) :
    logWeight (min 1 (2 * a)) ≤ 2 * logWeight a := by
  by_cases h : 2 * a ≤ 1
  · rw [min_eq_right h]
    unfold logWeight
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.log_le_log ha (by linarith)) 1) ha.le) (by norm_num)
  · rw [min_eq_left (le_of_not_ge h), logWeight, Real.log_one, sub_zero, mul_one]
    have hl := Real.log_nonpos ha.le h₁
    unfold logWeight
    nlinarith only [mul_nonneg ha.le (neg_nonneg.mpr hl), lt_of_not_ge h]

private theorem logWeight_le_double_half {a : ℝ} (ha : 0 < a) :
    logWeight a ≤ 2 * logWeight (a / 2) := by
  have hlog := Real.log_le_log (by positivity : 0 < a / 2) (by linarith : a / 2 ≤ a)
  unfold logWeight
  nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hlog)]

private theorem volume_eq_restrict {s : Set ℝ} (hs : s ⊆ unitInterval) : volume s = μ s := by
  rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_left.mpr hs]

private theorem pairProduct_one_le {x : ℝ} (hx : x ∈ unitInterval) (n : ℕ) :
    1 ≤ pairProduct (fun i => lurothDigitSeq x (n + i)) := by
  have hd (k : ℕ) : (2 : ℝ) ≤ lurothDigitSeq x k := by exact_mod_cast digit_ge_two hx k
  unfold pairProduct
  exact one_le_mul_of_one_le_of_one_le (by linarith [hd (n + (0 : Fin 2))])
    (by linarith [hd (n + (1 : Fin 2))])

end Helpers

/-- **Tan–Zhou theorem (Lüroth analogue of Khintchine's theorem).** Let $\psi$ be a non-increasing
function from the natural numbers (including $0$) to $(0, 1]$ that is not identically $1$, that
is, $\psi(q) < 1$ for some $q$, and let $L(\psi)$ be the set of Lüroth $\psi$-well approximable
numbers. If the series $\sum_{q \ge 1} -\psi(q) \log \psi(q) / q$ converges, then $L(\psi)$ has
Lebesgue measure $0$; if it diverges, then $L(\psi)$ has Lebesgue measure $1$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 4 (Tan and
Zhou). -/
public theorem volume_lurothWellApproximableSet (ψ : ℕ → ℝ)
    (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1) (hψne : ∃ q, ψ q < 1) (hψ : Antitone ψ) :
    (Summable (fun q : ℕ => -ψ q * Real.log (ψ q) / q) →
        volume (lurothWellApproximableSet ψ) = 0) ∧
      (¬ Summable (fun q : ℕ => -ψ q * Real.log (ψ q) / q) →
        volume (lurothWellApproximableSet ψ) = 1)
    := by
  have hsum {B : ℕ} (hB : 1 < B) :
      Summable (fun n => logWeight (ψ (B ^ n))) ↔
        Summable (fun q : ℕ => -ψ q * Real.log (ψ q) / q) :=
    (summable_geometric_logWeight_iff ψ hψ0 hψ1 hψ hB).trans
      (summable_logWeight_iff ψ hψ0 hψ1 hψne hψ)
  constructor
  · intro hs
    let v (n : ℕ) := min 1 (2 * ψ (2 ^ n))
    have hv₀ (n : ℕ) : 0 < v n := lt_min (by norm_num) (mul_pos (by norm_num) (hψ0 _))
    have hv₁ (n : ℕ) : v n ≤ 1 := min_le_left _ _
    have hvol := (volume_pairLimsup v hv₀ hv₁).1 (((hsum one_lt_two).mpr hs).mul_left 2
      |>.of_nonneg_of_le (fun n => logWeight_nonneg (hv₀ n) (hv₁ n))
        (fun n => logWeight_min_double_le (hψ0 _) (hψ1 _)))
    apply le_antisymm _ zero_le
    rw [← hvol]
    apply measure_mono
    rintro x ⟨hx, ha⟩
    refine ⟨hx, ha.mono fun n hn => ?_⟩
    let d := lurothDigitSeq x
    let q := lurothDenominator d n
    let p := pairProduct (fun i => d (n + i))
    have hq : (0 : ℝ) < q := Nat.cast_pos.mpr
      (exists_not_antitone_dimH_lurothWellApproximableSet_eq_zero.denominator_pos hx n)
    have he : (2 * p)⁻¹ < ψ (2 ^ n) :=
      ((approximation_bounds hx n).2.1.trans ((lt_div_iff₀ hq).mp hn)).trans_le
        (hψ (pow_le_denominator hx n))
    change (min 1 (2 * ψ (2 ^ n)))⁻¹ ≤ p
    by_cases h : 2 * ψ (2 ^ n) ≤ 1
    · rw [min_eq_right h]
      have hp := (approximation_bounds hx n).1
      have h₂ : (0 : ℝ) < 2 := by norm_num
      have hi := inv_anti₀ (inv_pos.mpr (mul_pos h₂ hp)) he.le
      rw [inv_inv] at hi
      rw [mul_inv_rev]
      calc
        _ ≤ (2 * p) * 2⁻¹ := mul_le_mul_of_nonneg_right hi (by positivity)
        _ = _ := by ring
    · rw [min_eq_left (le_of_not_ge h), inv_one]
      exact pairProduct_one_le hx n
  · intro hs
    obtain ⟨B, hB, hpow⟩ := ae_denominator_le_pow
    let v (n : ℕ) := ψ (B ^ n) / 2
    have hv₀ (n : ℕ) : 0 < v n := half_pos (hψ0 _)
    have hv₁ (n : ℕ) : v n ≤ 1 := by dsimp [v]; linarith [hψ1 (B ^ n)]
    have hdiv : ¬ Summable (fun n => logWeight (v n)) := by
      intro hs'
      exact hs ((hsum hB).mp ((hs'.mul_left 2).of_nonneg_of_le
        (fun n => logWeight_nonneg (hψ0 _) (hψ1 _)) (fun n => logWeight_le_double_half (hψ0 _))))
    have hvol := (volume_pairLimsup v hv₀ hv₁).2 hdiv
    have hsub : pairLimsup v ≤ᵐ[μ] lurothWellApproximableSet ψ := by
      filter_upwards [hpow] with x hx
      rintro ⟨hxu, he⟩
      refine ⟨hxu, (he.and_eventually hx).mono fun n hn => ?_⟩
      have hq : (0 : ℝ) < lurothDenominator (lurothDigitSeq x) n := Nat.cast_pos.mpr
        (exists_not_antitone_dimH_lurothWellApproximableSet_eq_zero.denominator_pos hxu n)
      apply (lt_div_iff₀ hq).mpr
      have hi := inv_anti₀ (inv_pos.mpr (hv₀ n)) hn.1
      rw [inv_inv] at hi
      exact (((approximation_bounds hxu n).2.2.trans hi).trans_lt
        (half_lt_self (hψ0 _))).trans_le (hψ hn.2)
    apply le_antisymm
    · simpa using measure_mono (μ := volume) (lurothWellApproximableSet_subset_Ioc ψ)
    · have hvsub : pairLimsup v ⊆ unitInterval := fun _ hx => hx.1
      rw [← hvol, volume_eq_restrict hvsub,
        volume_eq_restrict (lurothWellApproximableSet_subset_Ioc ψ)]
      exact measure_mono_ae hsub

end

end MetaMathlibExt
