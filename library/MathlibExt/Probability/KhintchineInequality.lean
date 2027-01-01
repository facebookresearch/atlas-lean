/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open scoped MeasureTheory

namespace MetaMathlibExt

section

/-- Second moment of a Rademacher sum equals the sum of squared coefficients. -/
private theorem kh_second_moment (N : ℕ) (a : Fin N → ℝ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ε : Fin N → Ω → ℝ)
    (hmeas : ∀ i, Measurable (ε i))
    (hae : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    (hmean : ∀ i, MeasureTheory.integral μ (ε i) = 0)
    (hindep : ProbabilityTheory.iIndepFun ε μ) :
    MeasureTheory.integral μ (fun ω => ((∑ i, a i * ε i ω) ^ 2)) = ∑ i, (a i) ^ 2 := by
  have hL (i) : MeasureTheory.MemLp (fun ω => a i * ε i ω) 2 μ :=
    .of_bound ((hmeas i).const_mul _).aestronglyMeasurable |a i| <| by
      filter_upwards [hae i] with ω h
      rcases h with h | h <;> simp [h]
  have hm (i) : MeasureTheory.integral μ (fun ω => a i * ε i ω) = 0 := by
    rw [MeasureTheory.integral_const_mul, hmean i, mul_zero]
  have hsum : MeasureTheory.integral μ (∑ i, fun ω => a i * ε i ω) = 0 := by
    simp_rw [Finset.sum_fn]
    rw [MeasureTheory.integral_finsetSum _ fun i _ => (hL i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => hm i
  have hvar := ProbabilityTheory.IndepFun.variance_sum (fun i (_ : i ∈ Finset.univ) => hL i)
    fun i _ j _ hij => (hindep.indepFun hij).comp (measurable_const_mul (a i))
      (measurable_const_mul (a j))
  rw [ProbabilityTheory.variance_of_integral_eq_zero
    (MeasureTheory.memLp_finsetSum' _ fun i _ => hL i).aemeasurable hsum] at hvar
  simp_rw [Finset.sum_apply] at hvar
  rw [hvar]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ProbabilityTheory.variance_of_integral_eq_zero (hL i).aemeasurable (hm i),
    MeasureTheory.integral_congr_ae (g := fun _ => a i ^ 2)]
  · simp
  · filter_upwards [hae i] with ω h
    rcases h with h | h <;> simp [h]

/-- Even moments of a Rademacher sum. On a probability space let `ε 1, …, ε N` be independent
measurable real random variables of mean zero, each a.e. equal to `1` or `-1`, let `a 1, …, a N` be
real numbers and let `S = ∑ i, a i * ε i`. Then `E[S^{2k}] ≤ (2k)! (∑ i, (a i)²)^k` for every
natural number `k`. -/
private theorem kh_even_moment (N : ℕ) (a : Fin N → ℝ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ε : Fin N → Ω → ℝ)
    (hmeas : ∀ i, Measurable (ε i))
    (hae : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    (hmean : ∀ i, MeasureTheory.integral μ (ε i) = 0)
    (hindep : ProbabilityTheory.iIndepFun ε μ) (k : ℕ) :
    MeasureTheory.integral μ (fun ω => (∑ i, a i * ε i ω) ^ (2 * k))
      ≤ (Nat.factorial (2 * k) : ℝ) * (∑ i, (a i) ^ 2) ^ k := by
  have hV0 : (0 : ℝ) ≤ ∑ i, (a i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  -- The cases `k = 0`, `k = 1` (the second moment) and `∑ aᵢ² = 0` are direct.
  obtain rfl | rfl | hk : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  · simp
  · rw [mul_one, kh_second_moment N a Ω μ ε hmeas hae hmean hindep, pow_one]
    exact le_mul_of_one_le_left hV0 (by norm_num)
  obtain h0 | hV := hV0.eq_or_lt
  · have ha (i) : a i = 0 := by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i)).1 h0.symm i
    simp [ha, show k ≠ 0 by omega]
  -- By Hoeffding's lemma `S = ∑ aᵢ εᵢ` is sub-Gaussian with variance proxy `V = ∑ aᵢ²`.
  have hsub : ProbabilityTheory.HasSubgaussianMGF (fun ω => ∑ i, a i * ε i ω)
      (∑ i, ⟨a i ^ 2, sq_nonneg _⟩ * (‖(1 : ℝ) - -1‖₊ / 2) ^ 2) μ :=
    .sum_of_iIndepFun (hindep.comp (fun i x => a i * x) fun i => measurable_const_mul (a i))
      fun i _ => (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (hmeas i).aemeasurable (by
          filter_upwards [hae i] with ω h
          rcases h with h | h <;> simp [h]) (hmean i)).const_mul (a i)
  have hc : ((∑ i, ⟨a i ^ 2, sq_nonneg _⟩ * (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : NNReal) : ℝ)
      = ∑ i, a i ^ 2 := by
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i _ => (NNReal.coe_mul _ _).trans ?_
    change a i ^ 2 * (((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : NNReal) : ℝ) = _
    norm_num
  set V := ∑ i, a i ^ 2
  -- At `t = 2 / √V`, `S^{2k} ≤ (2k)! (V/4)^k cosh (t S)` and `E[cosh (t S)] ≤ e² ≤ 4^k`.
  have ht : (2 / √V) ^ 2 = 4 / V := by rw [div_pow, Real.sq_sqrt hV.le]; norm_num
  have hpt (ω) : (∑ i, a i * ε i ω) ^ (2 * k) ≤ (Nat.factorial (2 * k) * (V / 4) ^ k : ℝ) *
      Real.cosh (2 / √V * ∑ i, a i * ε i ω) := by
    have h := le_hasSum (Real.hasSum_cosh (2 / √V * ∑ i, a i * ε i ω)) k
      fun j _ => div_nonneg ((even_two_mul j).pow_nonneg _) (Nat.cast_nonneg _)
    rw [mul_pow, pow_mul (2 / √V), ht, div_le_iff₀ (by positivity)] at h
    calc _ = (V / 4) ^ k * ((4 / V) ^ k * (∑ i, a i * ε i ω) ^ (2 * k)) := by
          rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ four_ne_zero, div_self hV.ne', one_pow,
            one_mul]
      _ ≤ (V / 4) ^ k * (Real.cosh (2 / √V * ∑ i, a i * ε i ω) * Nat.factorial (2 * k)) := by
          gcongr
      _ = _ := by ring
  have hexp (t : ℝ) (h : t ^ 2 = 4 / V) :
      MeasureTheory.integral μ (fun ω => Real.exp (t * ∑ i, a i * ε i ω)) ≤ 4 ^ k := by
    refine (hsub.mgf_le t).trans ?_
    rw [hc, h, mul_div_cancel₀ _ hV.ne']
    have h1 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    calc Real.exp (4 / 2) = Real.exp (1 / 2) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (1 / (1 - 1 / 2)) ^ 4 := by gcongr
      _ = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ k := by gcongr; norm_num
  have hi := hsub.integrable_exp_mul
  have hcosh : MeasureTheory.integral μ (fun ω => Real.cosh (2 / √V * ∑ i, a i * ε i ω))
      ≤ 4 ^ k := by
    simp_rw [Real.cosh_eq, ← neg_mul]
    rw [MeasureTheory.integral_div, MeasureTheory.integral_add (hi _) (hi _)]
    linarith [hexp _ ht, hexp (-(2 / √V)) (by rw [neg_sq, ht])]
  have hic : MeasureTheory.Integrable (fun ω => Real.cosh (2 / √V * ∑ i, a i * ε i ω)) μ := by
    simp_rw [Real.cosh_eq, ← neg_mul]
    exact ((hi _).add (hi _)).div_const 2
  calc _ ≤ (Nat.factorial (2 * k) * (V / 4) ^ k : ℝ) *
        MeasureTheory.integral μ (fun ω => Real.cosh (2 / √V * ∑ i, a i * ε i ω)) := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_mono_of_nonneg
          (.of_forall fun ω => (even_two_mul k).pow_nonneg _) (hic.const_mul _) (.of_forall hpt)
    _ ≤ (Nat.factorial (2 * k) * (V / 4) ^ k : ℝ) * 4 ^ k := by gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ four_ne_zero]

/-- Measurability of a Rademacher sum. -/
private theorem kh_S_meas (N : ℕ) (a : Fin N → ℝ) (Ω : Type*) [MeasurableSpace Ω]
    (ε : Fin N → Ω → ℝ) (hmeas : ∀ i, Measurable (ε i)) :
    Measurable (fun ω => ∑ i, a i * ε i ω) :=
  Finset.measurable_sum _ (fun i _ => (hmeas i).const_mul _)

/-- A Rademacher sum is a.e. bounded by the sum of absolute coefficients. -/
private theorem kh_S_bound (N : ℕ) (a : Fin N → ℝ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (ε : Fin N → Ω → ℝ) (hae : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1) :
    ∀ᵐ ω ∂μ, ‖(∑ i, a i * ε i ω)‖ ≤ ∑ i, |a i| := by
  filter_upwards [MeasureTheory.ae_all_iff.2 hae] with ω h
  refine norm_sum_le_of_le _ fun i _ => ?_
  rcases h i with h | h <;> simp [h]

/-- A Rademacher sum is in every `MemLp` space. -/
private theorem kh_S_memlp (N : ℕ) (a : Fin N → ℝ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ε : Fin N → Ω → ℝ) (hmeas : ∀ i, Measurable (ε i))
    (hae : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1) (p : ENNReal) :
    MeasureTheory.MemLp (fun ω => ∑ i, a i * ε i ω) p μ :=
  MeasureTheory.MemLp.of_bound (kh_S_meas N a Ω ε hmeas).aestronglyMeasurable _
    (kh_S_bound N a Ω μ ε hae)

/-- For a measurable `f : Ω → ℝ` and `0 ≤ q`, the real value of `∫⁻ ‖f‖ₑ ^ q` is the Bochner
integral of `|f| ^ q`. -/
private theorem kh_toReal_lintegral_enorm_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (f : Ω → ℝ) (hf : Measurable f) {q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ ω, ‖f ω‖ₑ ^ q ∂μ).toReal = MeasureTheory.integral μ (fun ω => |f ω| ^ q) := by
  have h := MeasureTheory.integral_toReal (μ := μ) (f := fun ω => ‖f ω‖ₑ ^ q)
    (hf.aemeasurable.eNorm.pow_const q)
    (Filter.Eventually.of_forall fun ω => ENNReal.rpow_lt_top_of_nonneg hq
      (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_ne_top))
  simpa only [← ENNReal.toReal_rpow, toReal_eNorm, Real.norm_eq_abs] using h.symm

/-- The `eLpNorm` of a Rademacher sum equals the `rpow` moment in the goal. -/
private theorem kh_ebridge (N : ℕ) (a : Fin N → ℝ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (ε : Fin N → Ω → ℝ)
    (hmeas : ∀ i, Measurable (ε i))
    {p : ℝ} (hp : 0 < p) :
    (MeasureTheory.eLpNorm (fun ω => ∑ i, a i * ε i ω) (ENNReal.ofReal p) μ).toReal
      = (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p) := by
  have hS := kh_S_meas N a Ω ε hmeas
  have hep0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have heptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal hep0 heptop
    hS.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  rw [← ENNReal.toReal_rpow, kh_toReal_lintegral_enorm_rpow μ _ hS hp.le]

/-- Lyapunov comparison of `rpow` moments on a probability space. -/
private theorem kh_lyapunov (N : ℕ) (a : Fin N → ℝ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ε : Fin N → Ω → ℝ)
    (hmeas : ∀ i, Measurable (ε i))
    (hae : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p)
      ≤ (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ q)) ^ (1 / q) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hfin : MeasureTheory.eLpNorm (fun ω => ∑ i, a i * ε i ω)
      (ENNReal.ofReal q) μ ≠ ⊤ :=
    (kh_S_memlp N a Ω μ ε hmeas hae _).eLpNorm_lt_top.ne
  have hle : MeasureTheory.eLpNorm (fun ω => ∑ i, a i * ε i ω) (ENNReal.ofReal p) μ
      ≤ MeasureTheory.eLpNorm (fun ω => ∑ i, a i * ε i ω) (ENNReal.ofReal q) μ :=
    MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)
  rw [← kh_ebridge N a Ω μ ε hmeas hp, ← kh_ebridge N a Ω μ ε hmeas hq]
  exact ENNReal.toReal_mono hfin hle

/-- The second `rpow` moment equals the root sum of squares. -/
private theorem kh_mom_two (N : ℕ) (a : Fin N → ℝ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ε : Fin N → Ω → ℝ)
    (hmeas : ∀ i, Measurable (ε i))
    (hae : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1)
    (hmean : ∀ i, MeasureTheory.integral μ (ε i) = 0)
    (hindep : ProbabilityTheory.iIndepFun ε μ) :
    (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ (2 : ℝ))) ^ (1 / 2 : ℝ)
      = Real.sqrt (∑ i, (a i) ^ 2) := by
  have h2 : (fun ω => |∑ i, a i * ε i ω| ^ (2 : ℝ))
      = fun ω => ((∑ i, a i * ε i ω) ^ 2) := by
    funext ω
    rw [Real.rpow_two, Even.pow_abs even_two]
  rw [h2, kh_second_moment N a Ω μ ε hmeas hae hmean hindep, ← Real.sqrt_eq_rpow]

/-- An even `rpow` moment equals the corresponding `Monoid.pow` moment. -/
private theorem kh_rpowint_eq_powint (N : ℕ) (a : Fin N → ℝ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (ε : Fin N → Ω → ℝ) (k : ℕ) :
    MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ ((2 * k : ℕ) : ℝ))
      = MeasureTheory.integral μ (fun ω => (∑ i, a i * ε i ω) ^ (2 * k)) := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards with ω
  rw [Real.rpow_natCast, Even.pow_abs ⟨k, by ring⟩]

/-- **Khintchine inequality.** For every real $p > 0$ there are constants $A_p > 0$ and $B_p > 0$
such that the following holds for every $N \in \mathbb{N}$, all real numbers $a_1, \dots, a_N$
and every probability space. Let $\varepsilon_1, \dots, \varepsilon_N$ be independent measurable
random variables, each almost surely equal to $1$ or $-1$ and each with mean $0$, and let
$S = \sum_{i=1}^N a_i \varepsilon_i$ and $\|a\|_2 = \big(\sum_{i=1}^N a_i^2\big)^{1/2}$. Then
$$A_p \|a\|_2 \le \big(\mathbb{E}\,|S|^p\big)^{1/p} \le B_p \|a\|_2.$$

Proves `Wanted` entry `khintchine_inequality`.

Source: statement `khintchine-s1`.

Source: https://en.wikipedia.org/wiki/Khintchine_inequality
-/
theorem khintchine_inequality :
    ∀ (p : ℝ), 0 < p →
      ∃ (A B : ℝ), 0 < A ∧ 0 < B ∧
        ∀ (N : ℕ) (a : Fin N → ℝ) (Ω : Type*) [MeasurableSpace Ω]
          (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
          (ε : Fin N → Ω → ℝ),
          (∀ i, Measurable (ε i)) →
          (∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1) →
          (∀ i, MeasureTheory.integral μ (ε i) = 0) →
          ProbabilityTheory.iIndepFun ε μ →
          A * Real.sqrt (∑ i, (a i) ^ 2) ≤
            Real.rpow
              (MeasureTheory.integral μ (fun ω => Real.rpow |∑ i, a i * ε i ω| p))
              (1 / p) ∧
          Real.rpow
            (MeasureTheory.integral μ (fun ω => Real.rpow |∑ i, a i * ε i ω| p))
            (1 / p) ≤
            B * Real.sqrt (∑ i, (a i) ^ 2) := by
  intro p hp
  have hpne : p ≠ 0 := hp.ne'
  refine ⟨min (1:ℝ) (24 ^ (-((2 - p) / p))),
    max (1:ℝ) ((Nat.factorial (2 * ⌈p / 2⌉₊) : ℝ)
      ^ (1 / ((2 * ⌈p / 2⌉₊ : ℕ) : ℝ))), ?_, ?_, ?_⟩
  · exact lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  · exact zero_lt_one.trans_le (le_max_left _ _)
  · intro N a Ω _ μ _ ε hmeas hae hmean hindep
    change min (1:ℝ) (24 ^ (-((2 - p) / p))) * Real.sqrt (∑ i, (a i) ^ 2) ≤
        (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p) ∧
      (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p) ≤
        max (1:ℝ) ((Nat.factorial (2 * ⌈p / 2⌉₊) : ℝ)
          ^ (1 / ((2 * ⌈p / 2⌉₊ : ℕ) : ℝ))) * Real.sqrt (∑ i, (a i) ^ 2)
    have hσnn : (0 : ℝ) ≤ ∑ i, (a i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => by positivity)
    have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (∑ i, (a i) ^ 2) :=
      Real.sqrt_nonneg _
    have hA_le1 : min (1:ℝ) (24 ^ (-((2 - p) / p))) ≤ 1 := min_le_left _ _
    have hB_ge1 : (1 : ℝ) ≤ max (1:ℝ) ((Nat.factorial (2 * ⌈p / 2⌉₊) : ℝ)
        ^ (1 / ((2 * ⌈p / 2⌉₊ : ℕ) : ℝ))) := le_max_left _ _
    have hMp_nonneg : (0 : ℝ) ≤
        MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p) :=
      MeasureTheory.integral_nonneg_of_ae (Filter.Eventually.of_forall
        (fun ω => Real.rpow_nonneg (abs_nonneg _) p))
    by_cases hσ : ∑ i, (a i) ^ 2 = 0
    · have ha0 : ∀ i, a i = 0 := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun i _ => by positivity : ∀ i ∈ Finset.univ, (0 : ℝ) ≤ (a i) ^ 2)).mp
          hσ
        intro i
        have hi := h i (Finset.mem_univ i)
        exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hi
      have hM0 : MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p)
          = 0 := by
        have heq : (fun ω => |∑ i, a i * ε i ω| ^ p) = fun _ => (0 : ℝ) := by
          funext ω
          have hSi : (∑ i, a i * ε i ω) = 0 := by simp [ha0]
          rw [hSi, abs_zero, Real.zero_rpow hp.ne']
        rw [heq]
        simp
      have hN0 : (MeasureTheory.integral μ
          (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p) = 0 := by
        rw [hM0, Real.zero_rpow (one_div_ne_zero hp.ne')]
      rw [hσ, Real.sqrt_zero, hN0]
      exact ⟨by simp, by simp⟩
    · have hσpos : (0 : ℝ) < ∑ i, (a i) ^ 2 :=
        lt_of_le_of_ne hσnn (Ne.symm hσ)
      have hN2 := kh_mom_two N a Ω μ ε hmeas hae hmean hindep
      have hlower : min (1:ℝ) (24 ^ (-((2 - p) / p)))
          * Real.sqrt (∑ i, (a i) ^ 2)
          ≤ (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p))
            ^ (1 / p) := by
        by_cases hp2 : 2 ≤ p
        · calc min (1:ℝ) (24 ^ (-((2 - p) / p))) * Real.sqrt (∑ i, (a i) ^ 2)
                ≤ 1 * Real.sqrt (∑ i, (a i) ^ 2) :=
                mul_le_mul_of_nonneg_right hA_le1 hsqrt_nonneg
            _ = Real.sqrt (∑ i, (a i) ^ 2) := one_mul _
            _ = (MeasureTheory.integral μ
                  (fun ω => |∑ i, a i * ε i ω| ^ (2 : ℝ))) ^ (1 / 2 : ℝ) :=
                hN2.symm
            _ ≤ (MeasureTheory.integral μ
                  (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p) :=
                kh_lyapunov N a Ω μ ε hmeas hae (by norm_num) hp2
        · have hAle : min (1:ℝ) (24 ^ (-((2 - p) / p)))
              ≤ 24 ^ (-((2 - p) / p)) := min_le_right _ _
          apply le_trans (mul_le_mul_of_nonneg_right hAle hsqrt_nonneg)
          have h4ppos : (0 : ℝ) < 4 - p := by linarith
          have h4pne : (4 : ℝ) - p ≠ 0 := ne_of_gt h4ppos
          have hp'pos : (0 : ℝ) < 2 / (4 - p) := div_pos (by norm_num) h4ppos
          have hq'pos : (0 : ℝ) < (2 - p) / (4 - p) :=
            div_pos (by linarith) h4ppos
          have hexp : p * (2 / (4 - p)) + 4 * ((2 - p) / (4 - p)) = 2 := by
            field_simp
            ring
          have hpq1 : 2 / (4 - p) + (2 - p) / (4 - p) = 1 := by
            rw [← add_div, show (2 : ℝ) + (2 - p) = 4 - p by ring,
              div_self h4pne]
          have hSaem : AEMeasurable (fun ω => ‖(∑ i, a i * ε i ω)‖ₑ) μ :=
            (kh_S_meas N a Ω ε hmeas).aemeasurable.enorm
          have hHoelder := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
            (f := fun ω => ‖(∑ i, a i * ε i ω)‖ₑ ^ p)
            (g := fun ω => ‖(∑ i, a i * ε i ω)‖ₑ ^ (4 : ℝ))
            (p := 2 / (4 - p)) (q := (2 - p) / (4 - p))
            (hSaem.pow_const p) (hSaem.pow_const 4)
            (div_nonneg (by norm_num) h4ppos.le)
            (div_nonneg (by linarith) h4ppos.le) hpq1
          have hLHS : (∫⁻ ω, (‖(∑ i, a i * ε i ω)‖ₑ ^ p) ^ (2 / (4 - p))
              * (‖(∑ i, a i * ε i ω)‖ₑ ^ (4 : ℝ)) ^ ((2 - p) / (4 - p)) ∂μ)
              = ∫⁻ ω, ‖(∑ i, a i * ε i ω)‖ₑ ^ (2 : ℝ) ∂μ := by
            apply MeasureTheory.lintegral_congr
            intro ω
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _
              (mul_pos hp hp'pos).le (mul_pos four_pos hq'pos).le, hexp]
          have hEof : ∀ q : ℝ, 0 < q →
              (∫⁻ ω, ‖(∑ i, a i * ε i ω)‖ₑ ^ q ∂μ)
                = ENNReal.ofReal (MeasureTheory.integral μ
                  (fun ω => |∑ i, a i * ε i ω| ^ q)) := by
            intro q hq
            have hfin := MeasureTheory.lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
              (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
              (kh_S_memlp N a Ω μ ε hmeas hae (ENNReal.ofReal q)).eLpNorm_lt_top
            rw [ENNReal.toReal_ofReal hq.le] at hfin
            rw [← kh_toReal_lintegral_enorm_rpow μ _ (kh_S_meas N a Ω ε hmeas) hq.le,
              ENNReal.ofReal_toReal hfin.ne]
          have hM4_nonneg : (0 : ℝ) ≤ MeasureTheory.integral μ
              (fun ω => |∑ i, a i * ε i ω| ^ (4 : ℝ)) :=
            MeasureTheory.integral_nonneg_of_ae (Filter.Eventually.of_forall
              (fun ω => Real.rpow_nonneg (abs_nonneg _) 4))
          have hM4 : MeasureTheory.integral μ
              (fun ω => |∑ i, a i * ε i ω| ^ (4 : ℝ))
              ≤ 24 * ((∑ i, (a i) ^ 2) ^ 2) := by
            have hconv : MeasureTheory.integral μ
                  (fun ω => |∑ i, a i * ε i ω| ^ (4 : ℝ))
                = MeasureTheory.integral μ
                  (fun ω => (∑ i, a i * ε i ω) ^ (2 * 2)) := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with ω
              rw [show (4 : ℝ) = (((2 * 2 : ℕ)) : ℝ) by norm_num,
                Real.rpow_natCast, Even.pow_abs ⟨2, by ring⟩]
            rw [hconv]
            have h := kh_even_moment N a Ω μ ε hmeas hae hmean hindep 2
            norm_num at h ⊢
            exact h
          have hSec : (∫⁻ ω, ‖(∑ i, a i * ε i ω)‖ₑ ^ (2 : ℝ) ∂μ)
              = ENNReal.ofReal (∑ i, (a i) ^ 2) := by
            rw [hEof 2 two_pos]
            simp_rw [Real.rpow_two, sq_abs]
            rw [kh_second_moment N a Ω μ ε hmeas hae hmean hindep]
          have hr1 : (0 : ℝ) ≤ 2 / (4 - p) :=
            div_nonneg (by norm_num) h4ppos.le
          have hr2 : (0 : ℝ) ≤ (2 - p) / (4 - p) :=
            div_nonneg (by linarith) h4ppos.le
          have hMr1 : (0 : ℝ) ≤ (MeasureTheory.integral μ
              (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (2 / (4 - p)) :=
            Real.rpow_nonneg hMp_nonneg _
          rw [hLHS, hSec] at hHoelder
          rw [hEof p hp, hEof 4 four_pos,
            ENNReal.ofReal_rpow_of_nonneg hMp_nonneg hr1,
            ENNReal.ofReal_rpow_of_nonneg hM4_nonneg hr2,
            ← ENNReal.ofReal_mul hMr1] at hHoelder
          have hreal : (∑ i, (a i) ^ 2)
              ≤ (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p))
                ^ (2 / (4 - p))
                * (MeasureTheory.integral μ
                  (fun ω => |∑ i, a i * ε i ω| ^ (4 : ℝ)))
                ^ ((2 - p) / (4 - p)) := by
            have hfin2 : (ENNReal.ofReal
                ((MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p))
                  ^ (2 / (4 - p))
                  * (MeasureTheory.integral μ
                    (fun ω => |∑ i, a i * ε i ω| ^ (4 : ℝ)))
                  ^ ((2 - p) / (4 - p)))) ≠ ⊤ := ENNReal.ofReal_ne_top
            have h1 := ENNReal.toReal_mono hfin2 hHoelder
            rwa [ENNReal.toReal_ofReal hσnn,
              ENNReal.toReal_ofReal (mul_nonneg
                (Real.rpow_nonneg hMp_nonneg _)
                (Real.rpow_nonneg hM4_nonneg _))] at h1
          have hM4rpow : (MeasureTheory.integral μ
              (fun ω => |∑ i, a i * ε i ω| ^ (4 : ℝ))) ^ ((2 - p) / (4 - p))
              ≤ 24 ^ ((2 - p) / (4 - p))
                * (∑ i, (a i) ^ 2) ^ (2 * ((2 - p) / (4 - p))) := by
            have hle := Real.rpow_le_rpow hM4_nonneg hM4 hr2
            have e1 : (((∑ i, (a i) ^ 2) ^ 2 : ℝ)) ^ (((2 - p) / (4 - p)) : ℝ)
                = (∑ i, (a i) ^ 2) ^ (2 * ((2 - p) / (4 - p))) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hσnn, Nat.cast_ofNat]
            rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 24)
              (pow_nonneg hσnn 2), e1] at hle
          have hkey : (∑ i, (a i) ^ 2)
              ≤ (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p))
                ^ (2 / (4 - p))
                * (24 ^ ((2 - p) / (4 - p))
                  * (∑ i, (a i) ^ 2) ^ (2 * ((2 - p) / (4 - p)))) :=
            le_trans hreal (mul_le_mul_of_nonneg_left hM4rpow
              (Real.rpow_nonneg hMp_nonneg _))
          have hKpos : (0 : ℝ) < 24 ^ ((2 - p) / (4 - p))
              * (∑ i, (a i) ^ 2) ^ (2 * ((2 - p) / (4 - p))) :=
            mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_pos_of_pos hσpos _)
          have hApart : (∑ i, (a i) ^ 2) ^ (1 - 2 * ((2 - p) / (4 - p)))
              * 24 ^ (-((2 - p) / (4 - p)))
              * (24 ^ ((2 - p) / (4 - p))
                * (∑ i, (a i) ^ 2) ^ (2 * ((2 - p) / (4 - p))))
              = (∑ i, (a i) ^ 2) := by
            have e1 : ((1 : ℝ) - 2 * ((2 - p) / (4 - p)))
                + (2 * ((2 - p) / (4 - p))) = 1 := by ring
            have e2 : ((-((2 - p) / (4 - p)) : ℝ)) + ((2 - p) / (4 - p))
                = 0 := by ring
            calc (∑ i, (a i) ^ 2) ^ (1 - 2 * ((2 - p) / (4 - p)))
                  * 24 ^ (-((2 - p) / (4 - p)))
                  * (24 ^ ((2 - p) / (4 - p))
                    * (∑ i, (a i) ^ 2) ^ (2 * ((2 - p) / (4 - p))))
                = ((∑ i, (a i) ^ 2) ^ (1 - 2 * ((2 - p) / (4 - p)))
                    * (∑ i, (a i) ^ 2) ^ (2 * ((2 - p) / (4 - p))))
                  * (24 ^ (-((2 - p) / (4 - p)))
                    * 24 ^ ((2 - p) / (4 - p))) := by ring
              _ = (∑ i, (a i) ^ 2) := by
                  rw [← Real.rpow_add hσpos,
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 24), e1, e2,
                    Real.rpow_one, Real.rpow_zero, mul_one]
          have hA_le : (∑ i, (a i) ^ 2) ^ (1 - 2 * ((2 - p) / (4 - p)))
              * 24 ^ (-((2 - p) / (4 - p)))
              ≤ (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p))
                ^ (2 / (4 - p)) := by
            have h2 : ((∑ i, (a i) ^ 2) ^ (1 - 2 * ((2 - p) / (4 - p)))
                * 24 ^ (-((2 - p) / (4 - p))))
                * (24 ^ ((2 - p) / (4 - p))
                  * (∑ i, (a i) ^ 2) ^ (2 * ((2 - p) / (4 - p))))
                ≤ (MeasureTheory.integral μ
                    (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (2 / (4 - p))
                  * (24 ^ ((2 - p) / (4 - p))
                    * (∑ i, (a i) ^ 2) ^ (2 * ((2 - p) / (4 - p)))) := by
              rw [hApart]
              exact hkey
            exact le_of_mul_le_mul_right h2 hKpos
          have hMp_eq : ((MeasureTheory.integral μ
              (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p))
              ^ (p * (2 / (4 - p)))
              = (MeasureTheory.integral μ (fun ω => |∑ i, a i * ε i ω| ^ p))
                ^ (2 / (4 - p)) := by
            rw [← Real.rpow_mul hMp_nonneg]
            congr 1
            field_simp
          have hRHS : (24 ^ (-((2 - p) / p))
              * Real.sqrt (∑ i, (a i) ^ 2)) ^ (p * (2 / (4 - p)))
              = 24 ^ (-((2 - p) / p) * (p * (2 / (4 - p))))
                * (∑ i, (a i) ^ 2) ^ ((p * (2 / (4 - p))) / 2) := by
            rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
              (Real.sqrt_nonneg _)]
            congr 1
            · rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]
            · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hσnn]
              congr 1
              ring
          have hE1 : (p * (2 / (4 - p))) / 2 = 1 - 2 * ((2 - p) / (4 - p)) := by
            field_simp
            ring
          have hE2 : -((2 - p) / p) * (p * (2 / (4 - p)))
              = -2 * ((2 - p) / (4 - p)) := by
            field_simp
          have hEpos : (0 : ℝ) < p * (2 / (4 - p)) := mul_pos hp hp'pos
          have hfin_step : (24 ^ (-((2 - p) / p))
              * Real.sqrt (∑ i, (a i) ^ 2)) ^ (p * (2 / (4 - p)))
              ≤ ((MeasureTheory.integral μ
                (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p))
                ^ (p * (2 / (4 - p))) := by
            rw [hRHS, hE1, hE2, hMp_eq]
            calc 24 ^ (-2 * ((2 - p) / (4 - p)))
                  * (∑ i, (a i) ^ 2) ^ (1 - 2 * ((2 - p) / (4 - p)))
                ≤ 24 ^ (-((2 - p) / (4 - p)))
                  * (∑ i, (a i) ^ 2) ^ (1 - 2 * ((2 - p) / (4 - p))) := by
                  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hσnn _)
                  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  linarith [hq'pos]
                _ = (∑ i, (a i) ^ 2) ^ (1 - 2 * ((2 - p) / (4 - p)))
                  * 24 ^ (-((2 - p) / (4 - p))) := by ring
                _ ≤ (MeasureTheory.integral μ
                    (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (2 / (4 - p)) :=
                  hA_le
          by_contra hlt
          have hlt' : (MeasureTheory.integral μ
              (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p)
              < 24 ^ (-((2 - p) / p)) * Real.sqrt (∑ i, (a i) ^ 2) :=
            lt_of_not_ge hlt
          have hlt'' := Real.rpow_lt_rpow
            (Real.rpow_nonneg hMp_nonneg _) hlt' hEpos
          rw [hMp_eq] at hlt''
          linarith [hfin_step]
      have hupper : (MeasureTheory.integral μ
          (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p)
          ≤ max (1:ℝ) ((Nat.factorial (2 * ⌈p / 2⌉₊) : ℝ)
            ^ (1 / ((2 * ⌈p / 2⌉₊ : ℕ) : ℝ)))
            * Real.sqrt (∑ i, (a i) ^ 2) := by
        by_cases hp2 : p ≤ 2
        · calc (MeasureTheory.integral μ
                (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p)
              ≤ (MeasureTheory.integral μ
                  (fun ω => |∑ i, a i * ε i ω| ^ (2 : ℝ))) ^ (1 / 2 : ℝ) :=
                kh_lyapunov N a Ω μ ε hmeas hae hp hp2
            _ = Real.sqrt (∑ i, (a i) ^ 2) := hN2
            _ ≤ max (1:ℝ) ((Nat.factorial (2 * ⌈p / 2⌉₊) : ℝ)
                ^ (1 / ((2 * ⌈p / 2⌉₊ : ℕ) : ℝ)))
                * Real.sqrt (∑ i, (a i) ^ 2) :=
                le_mul_of_one_le_left hsqrt_nonneg hB_ge1
        · have hkR : (1 : ℝ) ≤ (⌈p / 2⌉₊ : ℝ) := by
            have h1 : (1 : ℝ) < p / 2 := by linarith
            have h2 : p / 2 ≤ (⌈p / 2⌉₊ : ℝ) := Nat.le_ceil _
            linarith
          have hk1 : 1 ≤ ⌈p / 2⌉₊ := by exact_mod_cast hkR
          have hkne : (⌈p / 2⌉₊ : ℝ) ≠ 0 :=
            ne_of_gt (lt_of_lt_of_le (by norm_num) hkR)
          have hcast2 : ((2 * ⌈p / 2⌉₊ : ℕ) : ℝ)
              = 2 * (⌈p / 2⌉₊ : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_ofNat]
          have h2k : p ≤ ((2 * ⌈p / 2⌉₊ : ℕ) : ℝ) := by
            have h2 : p / 2 ≤ (⌈p / 2⌉₊ : ℝ) := Nat.le_ceil _
            have h3 : p ≤ 2 * (⌈p / 2⌉₊ : ℝ) := by linarith
            rwa [← hcast2] at h3
          have hqpos : (0 : ℝ) < ((2 * ⌈p / 2⌉₊ : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (by omega)
          have hexp_id : (⌈p / 2⌉₊ : ℝ)
              * (1 / ((2 * ⌈p / 2⌉₊ : ℕ) : ℝ)) = 1 / 2 := by
            rw [hcast2]
            field_simp
          have hMp_le : (MeasureTheory.integral μ
              (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p)
              ≤ (MeasureTheory.integral μ
                (fun ω => |∑ i, a i * ε i ω|
                  ^ (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ)))
                ^ (1 / (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ)) :=
            kh_lyapunov N a Ω μ ε hmeas hae hp h2k
          have hMbound : (MeasureTheory.integral μ
              (fun ω => |∑ i, a i * ε i ω| ^ (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ)))
              ≤ (Nat.factorial (2 * ⌈p / 2⌉₊) : ℝ)
                * ((∑ i, (a i) ^ 2) ^ ⌈p / 2⌉₊) := by
            rw [kh_rpowint_eq_powint N a Ω μ ε ⌈p / 2⌉₊]
            exact kh_even_moment N a Ω μ ε hmeas hae hmean hindep _
          have hMqnn : (0 : ℝ) ≤ (MeasureTheory.integral μ
              (fun ω => |∑ i, a i * ε i ω|
                ^ (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ))) :=
            MeasureTheory.integral_nonneg_of_ae (Filter.Eventually.of_forall
              (fun ω => Real.rpow_nonneg (abs_nonneg _) _))
          have hsqrt_id : (((∑ i, (a i) ^ 2) ^ ⌈p / 2⌉₊) : ℝ)
              ^ (1 / (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ))
              = Real.sqrt (∑ i, (a i) ^ 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hσnn, hexp_id,
              ← Real.sqrt_eq_rpow]
          have hbd2 : (MeasureTheory.integral μ
              (fun ω => |∑ i, a i * ε i ω|
                ^ (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ)))
              ^ (1 / (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ))
              ≤ ((Nat.factorial (2 * ⌈p / 2⌉₊) : ℝ)
                ^ (1 / (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ)))
                * Real.sqrt (∑ i, (a i) ^ 2) := by
            have hle := Real.rpow_le_rpow hMqnn hMbound
              (le_of_lt (one_div_pos.mpr hqpos))
            rwa [Real.mul_rpow (by positivity : (0 : ℝ)
                ≤ (Nat.factorial (2 * ⌈p / 2⌉₊) : ℝ))
              (pow_nonneg hσnn _), hsqrt_id] at hle
          calc (MeasureTheory.integral μ
                (fun ω => |∑ i, a i * ε i ω| ^ p)) ^ (1 / p)
              ≤ (MeasureTheory.integral μ
                  (fun ω => |∑ i, a i * ε i ω|
                    ^ (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ)))
                  ^ (1 / (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ)) := hMp_le
            _ ≤ ((Nat.factorial (2 * ⌈p / 2⌉₊) : ℝ)
                ^ (1 / (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ)))
                * Real.sqrt (∑ i, (a i) ^ 2) := hbd2
            _ ≤ max (1:ℝ) ((Nat.factorial (2 * ⌈p / 2⌉₊) : ℝ)
                ^ (1 / (((2 * ⌈p / 2⌉₊ : ℕ)) : ℝ)))
                * Real.sqrt (∑ i, (a i) ^ 2) := by
                apply mul_le_mul_of_nonneg_right _ hsqrt_nonneg
                exact le_max_right _ _
      exact ⟨hlower, hupper⟩
end

end MetaMathlibExt
