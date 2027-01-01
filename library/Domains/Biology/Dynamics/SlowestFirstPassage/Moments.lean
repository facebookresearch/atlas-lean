/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SlowestFirstPassage.Theorem
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities
import MathlibExt.Probability.Distributions.BinomialTail
import MathlibExt.Probability.Distributions.ExponentialOrderStatistics
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.MartingaleLpConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of the slowest first-passage times

The binomial upper tail gives the probability that an order statistic exceeds a threshold.
Bounding its derivative near both tails allows a comparison with exponential samples even
when the first-passage distribution has atoms.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real Finset Asymptotics
open WantedExt.Biology.SlowestFirstPassageWanted
open scoped ENNReal

namespace SlowestFirstPassage

/-! ## Binomial estimates -/

private theorem lower_sum {k n : ℕ} (hk : k ≤ n) (u : ℝ) :
    1 - binomTail n (k + 1) u = ∑ i ∈ range (k + 1),
      (n.choose i : ℝ) * (1 - u) ^ (n - i) * u ^ i := by
  induction k with
  | zero =>
    have h := binomTail_eq_mass_add_of_le (Nat.zero_le n) u
    rw [binomTail_zero] at h
    simpa using (sub_eq_iff_eq_add.mpr h)
  | succ k ih =>
    rw [sum_range_succ, ← ih (by omega)]
    have h := binomTail_eq_mass_add_of_le hk u
    linarith

-- Weight the terms with at most k successes by 2^(k-i), then sum over all i.
private theorem lower_bound {k n : ℕ} (hk : k ≤ n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 - binomTail n (k + 1) u ≤ 2 ^ k * exp (-(n : ℝ) * u / 2) := by
  have hu0 := hu.1
  have hv := sub_nonneg.mpr hu.2
  let f (i : ℕ) := (u / 2) ^ i * (1 - u) ^ (n - i) * (n.choose i : ℝ)
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  calc
    _ ≤ 2 ^ k * ∑ i ∈ range (k + 1), f i := by
      rw [lower_sum hk, mul_sum]
      refine sum_le_sum fun i hi => ?_
      calc
        _ = 2 ^ i * f i := by
          unfold f
          rw [← mul_assoc, ← mul_assoc, ← mul_pow]
          ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hi))) (hf i)
    _ ≤ 2 ^ k * ∑ i ∈ range (n + 1), f i := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega)) (fun i _ _ => hf i)) (by positivity)
    _ = 2 ^ k * (u / 2 + (1 - u)) ^ n := by rw [add_pow]
    _ ≤ 2 ^ k * exp (-(n : ℝ) * u / 2) := by
      have h : u / 2 + (1 - u) ≤ exp (-u / 2) := by linarith [add_one_le_exp (-u / 2)]
      rw [show -(n : ℝ) * u / 2 = n * (-u / 2) by ring, exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h n) (by positivity)

private theorem mass_bound {k n : ℕ} (hk : k ≤ n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (n.choose k : ℝ) * u ^ k * (1 - u) ^ (n - k) ≤ 2 ^ k * exp (-(n : ℝ) * u / 2) := by
  apply le_trans _ (lower_bound hk hu)
  rw [lower_sum hk, mul_right_comm]
  have hu0 := hu.1
  have hu1 := sub_nonneg.mpr hu.2
  exact single_le_sum (f := fun i => (n.choose i : ℝ) * (1 - u) ^ (n - i) * u ^ i)
    (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_self k))

private theorem tail_diff {k n : ℕ} (hk : k < n) (hn : 2 ≤ n)
    {l s v : ℝ} (hl : 0 ≤ l) (hs : s ∈ Set.Icc l 1) (hv : v ∈ Set.Icc l 1) :
    |binomTail n (k + 1) s - binomTail n (k + 1) v| ≤
      n * (2 ^ k * exp (-(n : ℝ) * l / 4)) * |s - v| := by
  have hd := hasDerivAt_binomTail (Nat.succ_le_succ (Nat.zero_le k)) hk
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (s - v)]
  apply (convex_Icc l 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt) _ hv hs
  intro x hx
  have hm := mass_bound (n := n - 1) (k := k) (by omega) (u := x) ⟨hl.trans hx.1, hx.2⟩
  have hx0 := hl.trans hx.1
  have hx1 := sub_nonneg.mpr hx.2
  rw [(hd x).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity), Nat.succ_sub_one,
    show n - k.succ = n - 1 - k by omega, mul_assoc, mul_assoc, ← mul_assoc _ (x ^ k)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply hm.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left hx.1 (by linarith : 0 ≤ (n : ℝ) - 1),
    mul_le_mul_of_nonneg_right h2 hl]

-- A power times an exponential, evaluated at z = exp(-x), has a two-sided exponential
-- envelope. For x < 0 absorb one additional power of z into the exponential.
private theorem envelope {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ,
      exp (-x) ^ (δ + 1) * exp (-a * exp (-x)) ≤ K * exp (-|x|) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (δ + 1 + 1) a ha
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  let f (z : ℝ) := z ^ (δ + 1 + 1) * exp (-a * z)
  have hc : ContinuousOn f (Set.Icc 1 T) := by
    intro z hz
    have hz' : z ≠ 0 := (zero_lt_one.trans_le hz.1).ne'
    unfold f
    fun_prop (disch := first | positivity | exact hz')
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
  let K := max 1 B
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K, zero_lt_one.trans_le hK, fun x => ?_⟩
  let z := exp (-x)
  have hz := exp_pos (-x)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have h1 : z ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have h2 : z ^ (δ + 1) ≤ z := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hz h1 (by linarith : (1 : ℝ) ≤ δ + 1)
    exact (mul_le_of_le_one_right (Real.rpow_pos_of_pos hz _).le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hz.le))).trans
        (h2.trans (le_mul_of_one_le_left hz.le hK))
  · have h1 : 1 ≤ z := one_le_exp_iff.mpr (by linarith)
    have h2 : f z ≤ K := by
      rcases le_total z T with h | h
      · exact (hB (Set.mem_image_of_mem f ⟨h1, h⟩)).trans (le_max_right _ _)
      · exact (hT z h).le.trans hK
    rw [abs_of_nonpos hx, neg_neg, show exp x = z⁻¹ by simp [z, exp_neg], ← div_eq_mul_inv,
      le_div_iff₀ hz]
    unfold f at h2
    rw [Real.rpow_add_one hz.ne'] at h2
    rwa [mul_right_comm] at h2

private theorem spectral_kernel (k : ℕ) {c δ C : ℝ} (hc : 0 < c) (hd : 0 < δ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), k < n → 2 ≤ n → ∀ x s v : ℝ,
      let u := exp (-x) / n
      s ∈ Set.Icc (c * u) 1 → v ∈ Set.Icc (c * u) 1 → |s - v| ≤ C * u ^ (δ + 1) →
      |binomTail n (k + 1) s - binomTail n (k + 1) v| ≤ K * (n : ℝ) ^ (-δ) * exp (-|x|) := by
  obtain ⟨K, hK, hb⟩ := envelope (by positivity : 0 < c / 4) hd
  refine ⟨2 ^ k * C * K, by positivity, ?_⟩
  intro n hk hn x s v u hs hv he
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx := exp_pos (-x)
  have hu : 0 < u := div_pos hx hn'
  apply (tail_diff hk hn (mul_pos hc hu).le hs hv).trans
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  rw [show -(n : ℝ) * (c * u) / 4 = -(c / 4) * exp (-x) by unfold u; field_simp]
  calc
    _ = (2 ^ k * C * (n : ℝ) ^ (-δ)) *
        (exp (-x) ^ (δ + 1) * exp (-(c / 4) * exp (-x))) := by
      unfold u
      rw [Real.div_rpow hx.le hn'.le, Real.rpow_add_one hn'.ne', Real.rpow_neg hn'.le]
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hb x) (by positivity :
      0 ≤ 2 ^ k * C * (n : ℝ) ^ (-δ))).trans (by exact le_of_eq (by ring))

private theorem upper_bound {k n : ℕ} (hk : k ≤ n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    binomTail n (k + 1) u ≤ n * u := by
  have hu0 := hu.1
  have hu1 := sub_nonneg.mpr hu.2
  have h : (1 - u) ^ n ≤ 1 - binomTail n (k + 1) u := by
    rw [lower_sum hk]
    simpa using single_le_sum (f := fun i => (n.choose i : ℝ) * (1 - u) ^ (n - i) * u ^ i)
      (fun _ _ => by positivity) (mem_range.mpr (Nat.succ_pos k))
  have hi := one_add_mul_le_pow (show -2 ≤ -u by linarith) n
  rw [← sub_eq_add_neg] at hi
  linarith

/-! ## Order statistics and shifted survival probabilities -/

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]

private def tail (P : Measure Ω) (X : Ω → ℝ) (t : ℝ) := P.real {ω | t < X ω}

private theorem tail_mem (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (t : ℝ) :
    tail P X t ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

private theorem tail_anti (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) :
    Antitone (tail P X) := fun _ _ h => measureReal_mono (fun _ hy => h.trans_lt hy)

private theorem tail_eq {X : Ω → ℝ} (hX : Measurable X) (P : Measure Ω)
    [IsProbabilityMeasure P] (t : ℝ) : tail P X t = 1 - P.real {ω | X ω ≤ t} := by
  have he : {ω | t < X ω} = {ω | X ω ≤ t}ᶜ := by ext; simp
  rw [tail, he, measureReal_compl (measurableSet_le hX measurable_const), probReal_univ]

private theorem tail_one {X : Ω → ℝ} (hX : Measurable X) (hpos : ∀ᵐ ω ∂P, 0 < X ω)
    {t : ℝ} (ht : t ≤ 0) : tail P X t = 1 := by
  have he : P {ω | t < X ω} = 1 := (mem_ae_iff_prob_eq_one
    (measurableSet_lt measurable_const hX)).mp (hpos.mono fun _ h => ht.trans_lt h)
  rw [tail, measureReal_def, he, ENNReal.toReal_one]

private theorem tail_exp {X : Ω → ℝ} (h : HasLaw X (expMeasure 1) P) {t : ℝ} (ht : 0 ≤ t) :
    tail P X t = exp (-t) := by
  have hm : NullMeasurableSet {ω | X ω ≤ t} P :=
    nullMeasurableSet_le h.aemeasurable aemeasurable_const
  rw [tail, show {ω | t < X ω} = {ω | X ω ≤ t}ᶜ by ext; simp,
    measureReal_compl₀ hm, probReal_univ, measureReal_le_of_hasLaw_expMeasure one_pos h ht,
    one_mul, sub_sub_cancel]

private theorem order_tail {τ : ℕ → Ω → ℝ} (hτ : ∀ i, Measurable (τ i))
    (hi : iIndepFun τ P) (hd : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    {k n : ℕ} (hk : k < n) (t : ℝ) :
    tail P (slowestOrderStatistic τ k n) t = binomTail n (k + 1) (tail P (τ 0) t) := by
  rw [tail_eq (measurable_slowestOrderStatistic hτ _ _)]
  have h := slowestOrderStatistic_cdf P τ hτ hi hd hk t
  rw [measureReal_def, h]
  change 1 - (∑ i ∈ range (k + 1), (n.choose i : ℝ) *
    (1 - tail P (τ 0) t) ^ (n - i) * tail P (τ 0) t ^ i) = _
  rw [← lower_sum hk.le, sub_sub_cancel]

private theorem tail_shift (P : Measure Ω) (X : Ω → ℝ) {r : ℝ} (hr : 0 < r) (b x : ℝ) :
    tail P (fun ω => r * X ω - b) x = tail P X ((x + b) / r) := by
  unfold tail
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, div_lt_iff₀ hr]
  rw [mul_comm r]
  exact lt_sub_iff_add_lt

/-! ## Comparing two centered samples under a spectral gap -/

private theorem shifted_gap {S : ℝ → ℝ} {r β A : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hgap : (fun t => S t - A * exp (-r * t)) =O[atTop] (fun t => exp (-β * t))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      |S ((t + log A) / r) - exp (-t)| ≤ C * exp (-t) ^ (β / r - 1 + 1) := by
  obtain ⟨B, hB, hb⟩ := hgap.exists_pos
  have ht : Tendsto (fun t => (t + log A) / r) atTop atTop :=
    (tendsto_atTop_add_const_right _ (log A) tendsto_id).atTop_div_const hr
  refine ⟨B * exp (-β * (log A / r)), by positivity, ?_⟩
  filter_upwards [ht.eventually hb.bound] with t h
  have he : A * exp (-r * ((t + log A) / r)) = exp (-t) := by
    rw [show -r * ((t + log A) / r) = -t - log A by field_simp; ring, exp_sub, exp_log hA]
    field_simp
  simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _), he] at h
  apply h.trans_eq
  rw [← exp_mul, mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring

-- On a bounded interval the lower bound follows from monotonicity and positivity at
-- a single large threshold. Below both supports there is no error at all.
private theorem global_gap {S V : ℝ → ℝ} {d C L : ℝ} (hd : 0 < d) (hC : 0 < C)
    (hS : Antitone S) (hV : Antitone V) (hs : ∀ t, S t ≤ 1) (hv : ∀ t, V t ≤ 1)
    (h0 : ∀ t ≤ L, S t = V t) (he : ∀ t, 0 ≤ t → V t = exp (-t))
    (hg : ∀ᶠ t in atTop, |S t - exp (-t)| ≤ C * exp (-t) ^ (d + 1)) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ t, S t = V t ∨
      S t ∈ Set.Icc (c * exp (-t)) 1 ∧ V t ∈ Set.Icc (c * exp (-t)) 1 ∧
        |S t - V t| ≤ D * exp (-t) ^ (d + 1) := by
  have hlim : Tendsto (fun t => C * exp (-t) ^ d) atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hd)).const_mul C
    simpa only [Function.comp_def, id_eq, ← neg_mul, exp_mul, mul_zero] using h
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hg.and (eventually_ge_atTop (0 : ℝ))).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  have hlarge (t : ℝ) (ht : T ≤ t) : exp (-t) / 2 ≤ S t ∧ V t = exp (-t) ∧
      |S t - V t| ≤ C * exp (-t) ^ (d + 1) := by
    obtain ⟨⟨h, ht0⟩, hsmall⟩ := hT t ht
    refine ⟨?_, he t ht0, by rwa [he _ ht0]⟩
    rw [Real.rpow_add_one (exp_pos _).ne', ← mul_assoc] at h
    linarith [(abs_le.mp h).1, mul_lt_mul_of_pos_right hsmall (exp_pos (-t))]
  let c := min (1 / 2) (exp (-T) / 2 / exp (-L))
  let D := max C (1 / (exp (-T) ^ (d + 1)))
  have hc : 0 < c := by unfold c; positivity
  have hD : 0 < D := hC.trans_le (le_max_left _ _)
  refine ⟨c, D, hc, hD, fun t => ?_⟩
  by_cases ht : t ≤ L
  · exact Or.inl (h0 _ ht)
  right
  rcases le_total T t with h | h
  · obtain ⟨hl, hv', hu⟩ := hlarge _ h
    have hct : c * exp (-t) ≤ exp (-t) / 2 := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by rw [← one_div]; exact min_le_left _ _)
        (exp_pos _).le
    exact ⟨⟨hct.trans hl, hs _⟩, ⟨by rw [hv']; linarith [exp_pos (-t)], hv _⟩,
      hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · obtain ⟨hl, hv', _⟩ := hlarge T le_rfl
    have hct : c * exp (-t) ≤ exp (-T) / 2 := by
      apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (neg_le_neg (not_le.mp ht).le)) hc.le)
      exact (le_div_iff₀ (exp_pos _)).mp (min_le_right _ _)
    have hlS := hct.trans (hl.trans (hS h))
    have hlV : c * exp (-t) ≤ V t := hct.trans (by linarith [hV h, exp_pos (-T)])
    have hb : 1 ≤ D * exp (-t) ^ (d + 1) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (exp_pos _).le (exp_le_exp.mpr (neg_le_neg h))
          (by positivity : 0 ≤ d + 1)) hD.le)
      exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
    refine ⟨⟨hlS, hs _⟩, ⟨hlV, hv _⟩, le_trans ?_ hb⟩
    have hct0 := mul_pos hc (exp_pos (-t))
    rw [abs_le]
    constructor <;> linarith [hs t, hv t]

private theorem spectral_diff {τ : ℕ → Ω → ℝ} (hτ : ∀ i, Measurable (τ i))
    (hi : iIndepFun τ P) (hd : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hp : ∀ᵐ ω ∂P, 0 < τ 0 ω) {E : ℕ → Ω' → ℝ} (hE : ∀ i, Measurable (E i))
    (hiE : iIndepFun E Q) (hl : ∀ i, HasLaw (E i) (expMeasure 1) Q)
    {r β A : ℝ} (hr : 0 < r) (hβ : r < β) (hA : 0 < A)
    (hgap : (fun t => tail P (τ 0) t - A * exp (-r * t)) =O[atTop] (fun t => exp (-β * t)))
    (k : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |tail P (fun ω => r * slowestOrderStatistic τ k n ω - (log n + log A)) x -
        tail Q (fun ω => slowestOrderStatistic E k n ω - log n) x| ≤
          K * (n : ℝ) ^ (-(β / r - 1)) * exp (-|x|) := by
  have hδ := sub_pos.mpr ((one_lt_div hr).mpr hβ)
  obtain ⟨C, hC, hg⟩ := shifted_gap hr hA hgap
  let S (t : ℝ) := tail P (τ 0) ((t + log A) / r)
  let V := tail Q (E 0)
  have hs : Antitone S := fun a b hab => tail_anti _ _
    (div_le_div_of_nonneg_right (by linarith) hr.le)
  have ho : ∀ t ≤ min (-log A) 0, S t = V t := by
    intro t ht
    obtain ⟨h1, h2⟩ := le_min_iff.mp ht
    have hv : V 0 = 1 := by simpa using tail_exp (hl 0) (le_refl (0 : ℝ))
    rw [show S t = 1 from tail_one (hτ 0) hp (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hr.le)]
    exact le_antisymm (hv.ge.trans ((tail_anti Q (E 0)) h2)) (tail_mem _ _ _).2
  obtain ⟨c, D, hc, hD, hb⟩ := global_gap hδ hC hs (tail_anti Q (E 0))
    (fun _ => (tail_mem _ _ _).2) (fun _ => (tail_mem _ _ _).2) ho
    (fun _ h => tail_exp (hl 0) h) hg
  obtain ⟨K, hK, hk⟩ := spectral_kernel k hc hδ hD
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_gt_atTop k, eventually_ge_atTop 2] with n hn hn2 x
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hE' : ∀ i, IdentDistrib (E i) (E 0) Q Q := fun i => (hl i).identDistrib (hl 0)
  have ht : tail Q (fun ω => slowestOrderStatistic E k n ω - log n) x =
      binomTail n (k + 1) (V (x + log n)) := by
    simpa only [one_mul, div_one, order_tail hE hiE hE' hn] using
      tail_shift Q (slowestOrderStatistic E k n) one_pos (log n) x
  rw [tail_shift P _ hr, order_tail hτ hi hd hn, ht, ← add_assoc]
  rcases hb (x + log n) with he | hu
  · change |binomTail n (k + 1) (S (x + log n)) - _| ≤ _
    rw [he, sub_self, abs_zero]; positivity
  · rw [neg_add, ← sub_eq_add_neg, exp_sub, exp_log hn0] at hu
    exact hk n hn hn2 x _ _ hu.1 hu.2.1 hu.2.2

/-! ## Signed moment integrals -/

-- Use a closed half-line on the left and an open one on the right. Both probabilities
-- can then be read directly from the same distribution function, including at its atoms.
private def side (P : Measure Ω) (X : Ω → ℝ) (left : Bool) (t : ℝ) : ℝ :=
  if left then P.real {ω | X ω ≤ -t} else tail P X t

private theorem side_neg {X : Ω → ℝ} (hX : Measurable X) (P : Measure Ω)
    [IsProbabilityMeasure P] (t : ℝ) : side P X true t = 1 - tail P X (-t) := by
  rw [tail_eq hX, sub_sub_cancel]; rfl

private theorem side_meas (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (l : Bool) :
    Measurable (side P X l) := by
  cases l
  · exact (tail_anti P X).measurable
  · have ha : Antitone (side P X true) := by
      intro x y h
      exact measureReal_mono (s₁ := {ω | X ω ≤ -y}) (s₂ := {ω | X ω ≤ -x})
        fun _ hw => le_trans hw (neg_le_neg h)
    exact ha.measurable

private theorem side_mem (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (l : Bool)
    (t : ℝ) : side P X l t ∈ Set.Icc (0 : ℝ) 1 := by
  cases l
  · exact tail_mem _ _ _
  · exact ⟨measureReal_nonneg, measureReal_le_one⟩

private def part (X : Ω → ℝ) (l : Bool) (ω : Ω) := max (if l then -X ω else X ω) 0

private def layer (P : Measure Ω) (X : Ω → ℝ) (l : Bool) (m : ℕ) (t : ℝ) :=
  side P X l t * t ^ m

private theorem layer_meas (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (l : Bool) (m : ℕ) : Measurable (layer P X l m) :=
  (side_meas P X l).mul (measurable_id.pow_const m)

private theorem layer_eq {X : Ω → ℝ} (hX : Measurable X) (P : Measure Ω)
    [IsProbabilityMeasure P] (l : Bool) (m : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (part X l ω ^ (m + 1)) ∂P) =
      ENNReal.ofReal (m + 1 : ℝ) * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (layer P X l m t) := by
  have ha : 0 ≤ᵐ[P] part X l := ae_of_all _ fun _ => le_max_right _ _
  have hm : Measurable (part X l) := by
    cases l
    · exact hX.max measurable_const
    · exact hX.neg.max measurable_const
  let A (t : ℝ) := if l then {ω | t ≤ part X l ω} else {ω | t < part X l ω}
  have h : (∫⁻ ω, ENNReal.ofReal (part X l ω ^ (m + 1 : ℝ)) ∂P) =
      ENNReal.ofReal (m + 1 : ℝ) * ∫⁻ t in Set.Ioi (0 : ℝ),
        P (A t) * ENNReal.ofReal (t ^ ((m + 1 : ℝ) - 1)) := by
    cases l
    · exact lintegral_rpow_eq_lintegral_meas_lt_mul P ha hm.aemeasurable (by positivity)
    · exact lintegral_rpow_eq_lintegral_meas_le_mul P ha hm.aemeasurable (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast,
    show ∀ z : ℝ, z ^ (m + 1 : ℝ) = z ^ (m + 1) from fun z => by
      rw [← Nat.cast_succ, Real.rpow_natCast]] at h
  rw [h]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have he : P (A t) = ENNReal.ofReal (side P X l t) := by
    cases l
    · simp [A, side, part, tail, lt_max_iff, ht'.not_gt, ofReal_measureReal (measure_ne_top P _)]
    · simp [A, side, part, le_max_iff, ht'.not_ge, le_neg, ofReal_measureReal (measure_ne_top P _)]
  rw [he, layer, ENNReal.ofReal_mul (side_mem _ _ _ _).1]

private theorem layer_part {X : Ω → ℝ} (hX : Measurable X) (l : Bool) (m : ℕ)
    (hi : IntegrableOn (layer P X l m) (Set.Ioi 0)) :
    Integrable (fun ω => part X l ω ^ (m + 1)) P ∧
      (∫ ω, part X l ω ^ (m + 1) ∂P) = (m + 1 : ℝ) * ∫ t in Set.Ioi 0, layer P X l m t := by
  have hm : Measurable (part X l) := by
    cases l
    · exact hX.max measurable_const
    · exact hX.neg.max measurable_const
  have ha : 0 ≤ᵐ[P] fun ω => part X l ω ^ (m + 1) := ae_of_all _ fun _ =>
    pow_nonneg (le_max_right _ _) _
  have ht : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] layer P X l m := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t h
    exact mul_nonneg (side_mem _ _ _ _).1 (pow_nonneg (Set.mem_Ioi.mp h).le _)
  have h := layer_eq hX P l m
  rw [← ofReal_integral_eq_lintegral_ofReal hi ht] at h
  have hp : Integrable (fun ω => part X l ω ^ (m + 1)) P := by
    refine ⟨(hm.pow_const _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ha).mpr ?_⟩
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨hp, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae ha hp.aestronglyMeasurable, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (integral_nonneg_of_ae ht)]

private theorem signed_moment {X : Ω → ℝ} (hX : Measurable X) (m : ℕ)
    (hi : ∀ l, IntegrableOn (layer P X l m) (Set.Ioi 0)) :
    Integrable (fun ω => X ω ^ (m + 1)) P ∧
    (∫ ω, X ω ^ (m + 1) ∂P) = (m + 1 : ℝ) * ((∫ t in Set.Ioi 0, layer P X false m t) +
      (-1 : ℝ) ^ (m + 1) * ∫ t in Set.Ioi 0, layer P X true m t) := by
  obtain ⟨hp, ep⟩ := layer_part hX false m (hi false)
  obtain ⟨hn, en⟩ := layer_part hX true m (hi true)
  have he : (fun ω => X ω ^ (m + 1)) = fun ω => part X false ω ^ (m + 1) +
      (-1 : ℝ) ^ (m + 1) * part X true ω ^ (m + 1) := by
    funext ω
    rcases le_total 0 (X ω) with h | h
    · simp [part, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [part, max_eq_right h, max_eq_left (neg_nonneg.mpr h), ← mul_pow]
  rw [he]
  refine ⟨hp.add (hn.const_mul _), ?_⟩
  rw [integral_add hp (hn.const_mul _), integral_const_mul, ep, en]
  ring

private theorem weight_int (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => exp (-a * t) * t ^ m) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ)) (p := 1)
    (by linarith : -1 < (m : ℝ)) one_pos ha
  simpa only [Real.rpow_one, Real.rpow_natCast, mul_comm (exp _)] using h

private theorem layer_int_of_bound {X : Ω → ℝ} {l : Bool} {C a : ℝ} (ha : 0 < a)
    (h : ∀ t, 0 < t → side P X l t ≤ C * exp (-a * t)) (m : ℕ) :
    IntegrableOn (layer P X l m) (Set.Ioi 0) := by
  apply ((weight_int m ha).const_mul C).mono' (layer_meas P X l m).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have ht' := (Set.mem_Ioi.mp ht).le
  rw [layer, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (side_mem P X l t).1 (pow_nonneg ht' m)),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h t ht) (pow_nonneg ht' _)

private theorem moment_limit {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} (hX : ∀ n, Measurable (X n))
    (hY : Measurable Y) (hc : ∀ t, Tendsto (fun n => P.real {ω | X n ω ≤ t}) atTop
      (𝓝 (Q.real {ω | Y ω ≤ t}))) {C : ℝ}
    (hb : ∀ᶠ n in atTop, ∀ l t, 0 < t → side P (X n) l t ≤ C * exp (-(1 / 2) * t))
    (m : ℕ) : Integrable (fun ω => Y ω ^ (m + 1)) Q ∧
      Tendsto (fun n => ∫ ω, X n ω ^ (m + 1) ∂P) atTop (𝓝 (∫ ω, Y ω ^ (m + 1) ∂Q)) := by
  have hs (l : Bool) (t : ℝ) :
      Tendsto (fun n => side P (X n) l t) atTop (𝓝 (side Q Y l t)) := by
    cases l
    · simpa only [side, Bool.false_eq_true, ite_false, tail_eq (hX _), tail_eq hY] using
        ((hc t).const_sub 1 : Tendsto (fun n => 1 - P.real {ω | X n ω ≤ t}) atTop _)
    · exact hc (-t)
  have hy (l : Bool) : IntegrableOn (layer Q Y l m) (Set.Ioi 0) :=
    layer_int_of_bound (C := C) (by norm_num : (0 : ℝ) < 1 / 2)
      (fun t ht => le_of_tendsto (hs l t) (hb.mono fun _ h => h l t ht)) m
  have hl (l : Bool) : Tendsto (fun n => ∫ t in Set.Ioi 0, layer P (X n) l m t)
      atTop (𝓝 (∫ t in Set.Ioi 0, layer Q Y l m t)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => C * (exp (-(1 / 2) * t) * t ^ m))
      (Eventually.of_forall fun n => (layer_meas P (X n) l m).aestronglyMeasurable) _
      ((weight_int m (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C)
    · exact ae_of_all _ fun t => (hs l t).mul_const (t ^ m)
    · filter_upwards [hb] with n hn
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht' := (Set.mem_Ioi.mp ht).le
      rw [layer, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (side_mem P (X n) l t).1 (pow_nonneg ht' m)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hn l t ht) (pow_nonneg ht' _)
  obtain ⟨hi, he⟩ := signed_moment hY m hy
  refine ⟨hi, ?_⟩
  rw [he]
  apply (((hl false).add ((hl true).const_mul ((-1 : ℝ) ^ (m + 1)))).const_mul
    (m + 1 : ℝ)).congr'
  filter_upwards [hb] with n hn
  exact (signed_moment (hX n) m (fun l => layer_int_of_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (hn l) m)).2.symm

private theorem moment_error {X : ℕ → Ω → ℝ} {Y : ℕ → Ω' → ℝ} (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) {K δ : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |tail P (X n) x - tail Q (Y n) x| ≤
      K * (n : ℝ) ^ (-δ) * exp (-|x|)) (m : ℕ)
    (hi : ∀ᶠ n in atTop, ∀ l, IntegrableOn (layer Q (Y n) l m) (Set.Ioi 0)) :
    (fun n => (∫ ω, X n ω ^ (m + 1) ∂P) - ∫ ω, Y n ω ^ (m + 1) ∂Q) =O[atTop]
      (fun n => (n : ℝ) ^ (-δ)) := by
  let W (t : ℝ) := exp (-(1 : ℝ) * t) * t ^ m
  have hW : IntegrableOn W (Set.Ioi 0) := weight_int m one_pos
  let D (n : ℕ) (l : Bool) (t : ℝ) := layer P (X n) l m t - layer Q (Y n) l m t
  have hb : ∀ᶠ n in atTop, ∀ l, ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖D n l t‖ ≤ K * (n : ℝ) ^ (-δ) * W t := by
    filter_upwards [h] with n hn l
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' := (Set.mem_Ioi.mp ht).le
    have hside : |side P (X n) l t - side Q (Y n) l t| ≤
        K * (n : ℝ) ^ (-δ) * exp (-t) := by
      cases l
      · simpa only [side, Bool.false_eq_true, ite_false, abs_of_nonneg ht'] using hn t
      · rw [side_neg (hX n), side_neg (hY n), sub_sub_sub_cancel_left, abs_sub_comm]
        simpa only [abs_neg, abs_of_nonneg ht'] using hn (-t)
    unfold D layer W
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg ht' m), neg_one_mul,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hside (pow_nonneg ht' _)
  have hid : ∀ᶠ n in atTop, ∀ l, IntegrableOn (D n l) (Set.Ioi 0) := by
    filter_upwards [hb] with n hn l
    exact (hW.const_mul _).mono' ((layer_meas P (X n) l m).sub
      (layer_meas Q (Y n) l m)).aestronglyMeasurable (hn l)
  have hd (l : Bool) : (fun n => ∫ t in Set.Ioi 0, D n l t) =O[atTop]
      (fun n => (n : ℝ) ^ (-δ)) := by
    apply IsBigO.of_bound (K * ∫ t in Set.Ioi 0, W t)
    filter_upwards [hb] with n hn
    apply (norm_integral_le_of_norm_le (hW.const_mul _) (hn l)).trans
    rw [integral_const_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-δ))]
    exact le_of_eq (by ring)
  apply (((hd false).add ((hd true).const_mul_left ((-1 : ℝ) ^ (m + 1)))).const_mul_left
    (m + 1 : ℝ)).congr' _ (EventuallyEq.rfl)
  filter_upwards [hid, hi] with n hd' hi'
  have hx (l : Bool) : IntegrableOn (layer P (X n) l m) (Set.Ioi 0) := by
    have he : D n l + layer Q (Y n) l m = layer P (X n) l m := by
      funext t; simp [D]
    rw [← he]; exact (hd' l).add (hi' l)
  rw [(signed_moment (hX n) m hx).2, (signed_moment (hY n) m hi').2]
  unfold D
  rw [integral_sub (hx false) (hi' false), integral_sub (hx true) (hi' true)]
  ring

/-! ## Uniform tail bounds for all logarithmic corrections -/

-- Beyond a fixed threshold, the variation of -p log t costs at most half the linear decay.
private theorem model_decay {p D x y : ℝ} (hD : 0 < D) (hp : 2 * |p| ≤ D) (hx : D ≤ x)
    (hy : x ≤ y) :
    y ^ (-p) * exp (-y) ≤ x ^ (-p) * exp (-x) * exp (-(1 / 2) * (y - x)) := by
  have h := Real.abs_log_sub_log_le hD (hx.trans hy) hx
  rw [abs_of_nonneg (sub_nonneg.mpr hy), le_div_iff₀' hD] at h
  have h' := mul_le_mul_of_nonneg_right hp (abs_nonneg (log y - log x))
  have hb := le_abs_self (-p * (log y - log x))
  rw [abs_mul, abs_neg] at hb
  rw [rpow_def_of_pos (hD.trans_le (hx.trans hy)), rpow_def_of_pos (hD.trans_le hx),
    ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith

private theorem survival_decay {r A p : ℝ} (hr : 0 < r) (hA : 0 < A) {X : Ω → ℝ}
    (h : tail P X ~[atTop] (fun t => A * (r * t) ^ (-p) * exp (-r * t))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      tail P X (y / r) ≤ M * tail P X (x / r) * exp (-(1 / 2) * (y - x)) := by
  let S (x : ℝ) := tail P X (x / r)
  let f (x : ℝ) := A * (x ^ (-p) * exp (-x))
  have hS : Antitone S := fun _ _ hxy => tail_anti _ _ (div_le_div_of_nonneg_right hxy hr.le)
  have hf : S ~[atTop] f := by
    refine (h.comp_tendsto (tendsto_id.atTop_div_const hr)).congr_right ?_
    filter_upwards with t
    simp only [Function.comp_apply, id_eq, f, neg_mul, mul_div_cancel₀ _ hr.ne', mul_assoc]
  have hpos (x : ℝ) (hx : 0 < x) : 0 < f x := by unfold f; positivity
  have hratio := (isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop 0).mono fun x hx => (hpos x hx).ne')).mp hf
  obtain ⟨D, hD⟩ := eventually_atTop.mp (((eventually_gt_atTop (0 : ℝ)).and
    (eventually_ge_atTop (2 * |p|))).and (hratio.eventually
      (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))))
  have hD0 := (hD D le_rfl).1.1
  have hD1 := (hD D le_rfl).1.2
  have large (x y : ℝ) (hx : D ≤ x) (hy : x ≤ y) :
      S y ≤ 4 * S x * exp (-(1 / 2) * (y - x)) := by
    have hx' : 1 / 2 < S x / f x := (hD x hx).2.1
    have hy' : S y / f y < 2 := (hD y (hx.trans hy)).2.2
    rw [lt_div_iff₀ (hpos x (hD0.trans_le hx))] at hx'
    rw [div_lt_iff₀ (hpos y (hD0.trans_le (hx.trans hy)))] at hy'
    have ht : f y ≤ f x * exp (-(1 / 2) * (y - x)) := by
      unfold f
      rw [mul_assoc A]
      exact mul_le_mul_of_nonneg_left (model_decay hD0 hD1 hx hy) hA.le
    linarith [mul_lt_mul_of_pos_right hx' (exp_pos (-(1 / 2) * (y - x)))]
  have he : 1 ≤ exp (D / 2) := one_le_exp_iff.mpr (by linarith)
  refine ⟨4 * exp (D / 2), by linarith, fun x y hx hy => ?_⟩
  have h0 : 0 ≤ S x := measureReal_nonneg
  change S y ≤ 4 * exp (D / 2) * S x * _
  rw [show 4 * exp (D / 2) * S x * exp (-(1 / 2) * (y - x)) =
    4 * S x * exp (D / 2 + -(1 / 2) * (y - x)) by rw [exp_add]; ring]
  by_cases hdy : D ≤ y
  · have h₁ := large (max x D) y (le_max_right _ _) (max_le hy hdy)
    refine h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hS (le_max_left _ _))
      (by norm_num)) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity))
    have hm : max x D ≤ x + D := max_le (by linarith) (by linarith)
    linarith
  · have h1 : 1 ≤ exp (D / 2 + -(1 / 2) * (y - x)) := one_le_exp_iff.mpr (by linarith)
    exact (hS hy).trans ((show S x ≤ 4 * S x by linarith).trans
      (le_mul_of_one_le_right (by positivity) h1))

private theorem left_estimate {u M y : ℝ} {n k : ℕ} (hk : k < n)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hM : 1 ≤ M)
    (h : 1 / 2 ≤ (n : ℝ) * (M * u * exp (-(1 / 2) * y))) :
    1 - binomTail n (k + 1) u ≤ (2 ^ k * (4 * M)) * exp (-(1 / 2) * y) := by
  apply (lower_bound hk.le hu).trans
  rw [mul_assoc, neg_mul, neg_div, exp_neg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hM' := zero_lt_one.trans_le hM
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp ((n : ℝ) * u / 2))
    (by positivity : 0 ≤ 4 * M * exp (-(1 / 2) * y))
  linarith [mul_pos hM' (exp_pos (-(1 / 2) * y))]

private theorem centered_bound {τ : ℕ → Ω → ℝ} (hτ : ∀ i, Measurable (τ i))
    (hi : iIndepFun τ P) (hd : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hp : ∀ᵐ ω ∂P, 0 < τ 0 ω) {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M)
    (hs : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      tail P (τ 0) (y / r) ≤ M * tail P (τ 0) (x / r) * exp (-(1 / 2) * (y - x)))
    {b : ℝ} {k n : ℕ} (hk : k < n) (hb : 0 ≤ b)
    (hc : (n : ℝ) * tail P (τ 0) (b / r) ∈ Set.Icc (1 / 2 : ℝ) 2) :
    ∀ l t, 0 < t → side P (fun ω => r * slowestOrderStatistic τ k n ω - b) l t ≤
      max (2 * M) (2 ^ k * (4 * M)) * exp (-(1 / 2) * t) := by
  intro l t ht
  have hM' := zero_lt_one.trans_le hM
  cases l
  · change tail P _ _ ≤ _
    rw [tail_shift P _ hr, order_tail hτ hi hd hk]
    apply (upper_bound hk.le (tail_mem _ _ _)).trans
    have h := hs b (t + b) hb (by linarith)
    rw [add_sub_cancel_right] at h
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
    rw [show (n : ℝ) * (M * tail P (τ 0) (b / r) * exp (-(1 / 2) * t)) =
      n * tail P (τ 0) (b / r) * M * exp (-(1 / 2) * t) by ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc.2 hM'.le).trans
      (le_max_left _ _)) (exp_pos _).le
  · rw [side_neg (((measurable_slowestOrderStatistic hτ k n).const_mul r).sub_const b),
      tail_shift P _ hr, order_tail hτ hi hd hk]
    rcases le_total (-t + b) 0 with h | h
    · rw [tail_one (hτ 0) hp (div_nonpos_of_nonpos_of_nonneg h hr.le),
        binomTail_one_right hk, sub_self]
      positivity
    · have h' := hs (-t + b) b h (by linarith)
      rw [show b - (-t + b) = t by ring] at h'
      exact (left_estimate hk (tail_mem _ _ _) hM (hc.1.trans
        (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)))).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

-- For fixed sample size there is no condition on b. These bounds also account for the
-- initial terms of an arbitrary admissible sequence in the uniform integrability claim.
private theorem fixed_layers {τ : ℕ → Ω → ℝ} (hτ : ∀ i, Measurable (τ i))
    (hi : iIndepFun τ P) (hd : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hp : ∀ᵐ ω ∂P, 0 < τ 0 ω) {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M)
    (hs : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      tail P (τ 0) (y / r) ≤ M * tail P (τ 0) (x / r) * exp (-(1 / 2) * (y - x)))
    (b : ℝ) {k n : ℕ} (hk : k < n) (m : ℕ) (l : Bool) :
    IntegrableOn (layer P (fun ω => r * slowestOrderStatistic τ k n ω - b) l m) (Set.Ioi 0) := by
  have hM' := zero_lt_one.trans_le hM
  cases l
  · apply layer_int_of_bound (C := n * M * exp (-(1 / 2) * b))
      (by norm_num : (0 : ℝ) < 1 / 2)
    intro t ht
    change tail P _ _ ≤ _
    rw [tail_shift P _ hr, order_tail hτ hi hd hk]
    apply (upper_bound hk.le (tail_mem _ _ _)).trans
    rw [mul_assoc, mul_assoc, ← exp_add, ← mul_add, add_comm b]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rcases le_total 0 (t + b) with h | h
    · simpa only [zero_div, tail_one (hτ 0) hp (le_refl 0), mul_one, sub_zero] using
        hs 0 (t + b) le_rfl h
    · exact (tail_mem _ _ _).2.trans (one_le_mul_of_one_le_of_one_le hM
        (one_le_exp_iff.mpr (by linarith)))
  · apply layer_int_of_bound (C := exp (b / 2)) (by norm_num : (0 : ℝ) < 1 / 2)
    intro t ht
    rw [← exp_add]
    by_cases h : t ≤ b
    · exact (side_mem _ _ _ _).2.trans (one_le_exp_iff.mpr (by linarith))
    rw [side_neg (((measurable_slowestOrderStatistic hτ k n).const_mul r).sub_const b),
      tail_shift P _ hr, order_tail hτ hi hd hk, tail_one (hτ 0) hp
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le), binomTail_one_right hk, sub_self]
    positivity

private theorem centered_int {τ : ℕ → Ω → ℝ} (hτ : ∀ i, Measurable (τ i))
    (hi : iIndepFun τ P) (hd : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hp : ∀ᵐ ω ∂P, 0 < τ 0 ω) {r A p : ℝ} (hr : 0 < r) (hA : 0 < A)
    (h : tail P (τ 0) ~[atTop] (fun t => A * (r * t) ^ (-p) * exp (-r * t)))
    (b : ℝ) (k n m : ℕ) :
    Integrable (fun ω => (r * slowestOrderStatistic τ k n ω - b) ^ m) P := by
  obtain ⟨M, hM, hs⟩ := survival_decay hr hA h
  rcases lt_or_ge k n with hk | hk
  · cases m with
    | zero => simp
    | succ m =>
      exact (signed_moment (((measurable_slowestOrderStatistic hτ k n).const_mul r).sub_const b)
        m (fixed_layers hτ hi hd hp hr hM hs b hk m)).1
  · have he : slowestOrderStatistic τ k n = fun _ => 0 := by
      funext ω
      unfold slowestOrderStatistic
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hk)]; rfl
    rw [he]; exact integrable_const _

private theorem centered_limit {τ : ℕ → Ω → ℝ} (hτ : ∀ i, Measurable (τ i))
    (hi : iIndepFun τ P) (hd : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hp : ∀ᵐ ω ∂P, 0 < τ 0 ω) {E : ℕ → Ω' → ℝ} (hE : ∀ i, Measurable (E i))
    (hiE : iIndepFun E Q) (hl : ∀ i, HasLaw (E i) (expMeasure 1) Q)
    {r A p : ℝ} (hr : 0 < r) (hA : 0 < A)
    (h : tail P (τ 0) ~[atTop] (fun t => A * (r * t) ^ (-p) * exp (-r * t)))
    {b : ℕ → ℝ} (hb : Tendsto (fun n => b n - referenceCenter A p n) atTop (𝓝 0))
    (k m : ℕ) : Integrable (fun ω => logArrival E k ω ^ m) Q ∧
      Tendsto (fun n => ∫ ω, (r * slowestOrderStatistic τ k n ω - b n) ^ m ∂P)
        atTop (𝓝 (∫ ω, logArrival E k ω ^ m ∂Q)) := by
  cases m with
  | zero => simp
  | succ m =>
    obtain ⟨M, hM, hs⟩ := survival_decay hr hA h
    have hc := ((slowest_firstPassage_limits P Q τ hτ hi hd hp E hE hiE hl A r p hA hr).2 h
      ).2.2.2.2.1 b hb
    have hlim := (hc.2 k).2.2.1
    have ht := tendsto_mul_survival A r p hA hr (tail P (τ 0)) h b hb 0
    simp only [zero_add, neg_zero, exp_zero] at ht
    apply moment_limit (C := max (2 * M) (2 ^ k * (4 * M)))
      (fun n => ((measurable_slowestOrderStatistic hτ k n).const_mul r).sub_const (b n))
      (measurable_logArrival hE k) _ _ m
    · intro t
      rw [measureReal_def, (hc.2 k).2.1 t]
      exact hlim t
    · filter_upwards [eventually_gt_atTop k, eventually_gt_atTop (2 : ℕ),
        ht.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))]
        with n hn hn' hh
      have hb' : 0 ≤ b n := by
        by_contra! hneg
        have hu := hh.2
        rw [tail_one (hτ 0) hp (div_nonpos_of_nonpos_of_nonneg hneg.le hr.le), mul_one] at hu
        exact (show (2 : ℝ) < n by exact_mod_cast hn').not_ge hu.le
      exact centered_bound hτ hi hd hp hr hM hs hn hb' ⟨hh.1.le, hh.2.le⟩

private theorem uniform_powers {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hi : ∀ n m : ℕ, Integrable (fun ω => X n ω ^ m) P)
    (h : ∀ m : ℕ, ∃ a, Tendsto (fun n => ∫ ω, X n ω ^ m ∂P) atTop (𝓝 a)) (m : ℕ) :
    UniformIntegrable (fun n ω => X n ω ^ m) 1 P := by
  obtain ⟨a, ha⟩ := h (m * 2)
  obtain ⟨B, hB⟩ := ha.bddAbove_range
  apply uniformIntegrable_one_of_eLpNorm_bdd (p := 2) (by norm_num) ENNReal.ofNat_ne_top
    (fun n => ((hX n).pow_const _).aestronglyMeasurable) (R := (B ^ ((2 : ℝ)⁻¹)).toNNReal)
  intro n
  have hm : MemLp (fun ω => X n ω ^ m) 2 P :=
    (memLp_two_iff_integrable_sq ((hX n).pow_const _).aestronglyMeasurable).mpr
      (by simpa only [pow_mul] using hi n (m * 2))
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top hm,
    ENNReal.toReal_ofNat, ENNReal.ofNNReal_toNNReal]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) _ (by norm_num)
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← pow_mul] using
    (hB (Set.mem_range_self n))

/-! ## Exact moments for the exponential comparison -/

-- ψ'(k+1), written as a tail of the series of reciprocal squares.
private def psi (k : ℕ) : ℝ := ∑' j : ℕ, (((j + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹

private theorem psi_succ (k : ℕ) : psi k = (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ + psi (k + 1) := by
  have h := (summable_nat_add_iff (k + 1)).mpr (Real.summable_nat_pow_inv.mpr
    (show 1 < 2 by decide))
  unfold psi
  simpa only [zero_add, show ∀ j : ℕ, j + 1 + (k + 1) = j + (k + 1 + 1) from
    fun j => by omega] using h.tsum_eq_zero_add

private theorem psi_pos (k : ℕ) : 0 < psi k := by
  rw [psi_succ]
  exact add_pos_of_pos_of_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

private theorem psi_zero : Tendsto psi atTop (𝓝 0) :=
  (tendsto_sum_nat_add (fun i : ℕ => ((i : ℝ) ^ 2)⁻¹)).comp (tendsto_add_atTop_nat 1)

private def U (k n : ℕ) (t : ℝ) := binomTail n (k + 1) (exp (-t))

private theorem U_bound {k n : ℕ} (hk : k ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    |U k n t| ≤ n * exp (-t) := by
  have h0 := (exp_pos (-t)).le
  have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h : 0 ≤ U k n t := by
    unfold U binomTail
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr h1) _)
  rw [abs_of_nonneg h]
  exact upper_bound hk ⟨h0, h1⟩

private theorem U_integrable {k n : ℕ} (hk : k ≤ n) (m : ℕ) :
    IntegrableOn (fun t => U k n t * t ^ m) (Set.Ioi 0) := by
  have hc : Continuous (U k n) := (continuous_binomTail _ _).comp continuous_id.neg.rexp
  apply ((weight_int m one_pos).const_mul (n : ℝ)).mono'
    (hc.mul (continuous_id.pow _)).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have h := (Set.mem_Ioi.mp ht).le
  rw [Pi.mul_apply, Pi.pow_apply, id_eq, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg h _), neg_one_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (U_bound hk h) (pow_nonneg h _)

private theorem U_limit {k n : ℕ} (hk : k ≤ n) (m : ℕ) :
    Tendsto (fun t => U k n t * t ^ m) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul (n : ℝ)
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht _), mul_comm (t ^ m), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (U_bound hk ht) (pow_nonneg ht _)

private theorem U_deriv {k n : ℕ} (hk : k ≤ n) (t : ℝ) : HasDerivAt (U k (n + 1))
    (((n + 1 : ℕ) : ℝ) * (U k n t - U k (n + 1) t)) t := by
  have he : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  have hd := (hasDerivAt_binomTail (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ n + 1)
    (exp (-t))).comp t he
  unfold U
  convert hd using 1
  · rfl
  rw [binomTail_succ_trials, Nat.add_sub_cancel, Nat.add_sub_cancel,
    show n + 1 - (k + 1) = n - k by omega]
  ring

-- Integrating (tU)' gives the increment of half the second moment in terms of the
-- new first moment, which is available from the exponential waiting-time theorem.
private theorem U_increment {k n : ℕ} (hk : k ≤ n) :
    (∫ t in Set.Ioi 0, U k (n + 1) t * t) = (∫ t in Set.Ioi 0, U k n t * t) +
      (∫ t in Set.Ioi 0, U k (n + 1) t) / ((n + 1 : ℕ) : ℝ) := by
  have hk' := hk.trans (Nat.le_succ n)
  have h0 (j : ℕ) (hj : k ≤ j) : IntegrableOn (U k j) (Set.Ioi 0) := by
    simpa only [pow_zero, mul_one] using U_integrable hj 0
  have h1 (j : ℕ) (hj : k ≤ j) : IntegrableOn (fun t => U k j t * t) (Set.Ioi 0) := by
    simpa only [pow_one] using U_integrable hj 1
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hlim : Tendsto (fun t => U k (n + 1) t * t) atTop (𝓝 0) := by
    simpa only [pow_one] using U_limit hk' 1
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t => U k (n + 1) t * t)
      (N * (U k n t * t - U k (n + 1) t * t) + U k (n + 1) t) t := by
    intro t _
    convert (U_deriv hk t).mul (hasDerivAt_id' t) using 1
    unfold N; ring
  have hi : IntegrableOn (fun t => N * (U k n t * t - U k (n + 1) t * t)) (Set.Ioi 0) :=
    ((h1 _ hk).sub (h1 _ hk')).const_mul N
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (f' := fun t =>
    N * (U k n t * t - U k (n + 1) t * t) + U k (n + 1) t) hd (hi.add (h0 _ hk')) hlim
  rw [integral_add hi (h0 _ hk'), integral_const_mul,
    integral_sub (h1 _ hk) (h1 _ hk'), mul_zero, sub_zero] at he
  change _ = _ + _ / N
  field_simp
  linarith

private theorem U_second {k n : ℕ} (hk : k ≤ n)
    (hmean : ∀ j, k < j → (∫ t in Set.Ioi 0, U k j t) = (harmonic j : ℝ) - harmonic k) :
    2 * (∫ t in Set.Ioi 0, U k n t * t) = psi k - psi n +
      ((harmonic n : ℝ) - harmonic k) ^ 2 := by
  induction n, hk using Nat.le_induction with
  | base => simp [U, binomTail_of_lt (Nat.lt_succ_self k)]
  | succ n hk ih =>
    rw [U_increment hk, hmean _ (by omega), harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, div_eq_mul_inv]
    have hpsi := psi_succ n
    rw [← inv_pow] at hpsi
    linarith

open MathlibExt.Probability.Statistics.Measurement
open MathlibExt.Probability.Distributions.ExponentialOrderStatistics

-- Relate the descending list convention on this page to the ascending finite tuple used
-- by mean_waiting_time. The sample indices begin at zero in both conventions.
private theorem exp_mean {E : ℕ → Ω' → ℝ} (hE : ∀ i, Measurable (E i))
    (hiE : iIndepFun E Q) {r : ℝ} (hr : 0 < r) (hl : ∀ i, HasLaw (E i) (expMeasure r) Q)
    {k n : ℕ} (hk : k < n) :
    (∫ ω, slowestOrderStatistic E k n ω ∂Q) = ((harmonic n : ℝ) - harmonic k) / r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  let X (i : Fin (m + k)) := E i.val
  let j : Fin (m + k) := ⟨m - 1, by omega⟩
  have he : slowestOrderStatistic E k (m + k) = fun ω => orderStatistic (fun i => X i ω) j := by
    funext ω
    have h (t : ℝ) : slowestOrderStatistic E k (m + k) ω ≤ t ↔
        orderStatistic (fun i => X i ω) j ≤ t := by
      rw [slowestOrderStatistic_le_iff E hk, orderStatistic_le_iff]
      have hc := card_filter_add_card_filter_not (s := range (m + k)) (fun i => t < E i ω)
      simp only [not_lt, card_range] at hc
      have heq : (univ.filter fun i => X i ω ≤ t).card =
          ((range (m + k)).filter fun i => E i ω ≤ t).card := by
        rw [card_filter, card_filter, Fin.sum_univ_eq_sum_range
          (fun i => if E i ω ≤ t then 1 else 0)]
      rw [heq, show j.val = m - 1 from rfl]; omega
    exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  have hX : iIndepFun X Q := hiE.precomp Fin.val_injective
  obtain ⟨hw, hW⟩ := mean_waiting_time (n := m) (b := k) (by omega) hr
    (fun i => hE i.val) (fun i => hl i.val) hX
  rw [he]
  exact hw.trans hW

omit [IsProbabilityMeasure Q] in
private theorem exp_positive {E : ℕ → Ω' → ℝ} (hl : ∀ i, HasLaw (E i) (expMeasure 1) Q) :
    ∀ᵐ ω ∂Q, 0 < E 0 ω := by
  have h : ∀ᵐ ω ∂Q, ∀ i, 0 < E i ω := PoissonProcess.ae_interarrival_pos
    (r := 1) one_pos (by simpa using hl)
  exact h.mono fun _ he => he 0

private theorem exp_tail_equiv {E : ℕ → Ω' → ℝ} (hl : ∀ i, HasLaw (E i) (expMeasure 1) Q) :
    tail Q (E 0) ~[atTop] (fun t : ℝ => 1 * ((1 : ℝ) * t) ^ (-(0 : ℝ)) * exp (-1 * t)) := by
  refine IsEquivalent.refl.congr_left ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [tail_exp (hl 0) ht]

private theorem exp_layer {E : ℕ → Ω' → ℝ} (hE : ∀ i, Measurable (E i))
    (hiE : iIndepFun E Q) {r : ℝ} (hr : 0 < r) (hl : ∀ i, HasLaw (E i) (expMeasure r) Q)
    {k n : ℕ} (hk : k < n) (m : ℕ) :
    Integrable (fun ω => (r * slowestOrderStatistic E k n ω) ^ (m + 1)) Q ∧
    (∫ ω, (r * slowestOrderStatistic E k n ω) ^ (m + 1) ∂Q) =
      (m + 1 : ℝ) * ∫ t in Set.Ioi 0, U k n t * t ^ m := by
  let Z (ω : Ω') := r * slowestOrderStatistic E k n ω
  have hm : Measurable Z := (measurable_slowestOrderStatistic hE k n).const_mul r
  have hi := fun i => (hl i).identDistrib (hl 0)
  have hp : ∀ᵐ ω ∂Q, 0 < E 0 ω :=
    (PoissonProcess.ae_interarrival_pos (r := ⟨r, hr.le⟩) (NNReal.coe_pos.mp hr) hl).mono
      fun _ h => h 0
  have htail (t : ℝ) : tail Q Z t = binomTail n (k + 1) (tail Q (E 0) (t / r)) := by
    simpa only [sub_zero, add_zero, order_tail hE hiE hi hk] using
      tail_shift Q (slowestOrderStatistic E k n) hr 0 t
  have hpos : layer Q Z false m =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t => U k n t * t ^ m) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    change tail Q Z t * t ^ m = _
    rw [htail, tail_eq (hE 0), measureReal_le_of_hasLaw_expMeasure hr (hl 0)
      (div_nonneg (Set.mem_Ioi.mp ht).le hr.le), mul_div_cancel₀ _ hr.ne', sub_sub_cancel]
    rfl
  have hneg : layer Q Z true m =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun _ => 0) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [layer, side_neg hm, htail,
      tail_one (hE 0) hp (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Set.mem_Ioi.mp ht).le)
        hr.le), binomTail_one_right hk, sub_self, zero_mul]
  have h : ∀ l, IntegrableOn (layer Q Z l m) (Set.Ioi 0) := by
    rintro (_ | _)
    · exact (U_integrable hk.le m).congr hpos.symm
    · exact (integrable_zero _ _ _).congr hneg.symm
  obtain ⟨h₁, h₂⟩ := signed_moment hm m h
  rw [integral_congr_ae hpos, integral_congr_ae hneg, integral_zero, mul_zero, add_zero] at h₂
  exact ⟨h₁, h₂⟩

/-- **Exact exponential comparison moments.** For independent measurable exponential times
of rate `r > 0` and `k < n`, shift the `(k+1)`-st largest of the first `n` by `log A / r`
with `A > 0`. Its mean is `(Hₙ - Hₖ + log A) / r` and its variance is the sum of reciprocal
squares from `k+1` to `n`, divided by `r²`. The unshifted mean is the result of
`MathlibExt.Probability.Distributions.ExponentialOrderStatistics.mean_waiting_time`.

Source: [S. D. Lawley and J. Johnson, *Slowest first passage times, redundancy, and menopause
timing* (arXiv v2: Theorems 2 and 4 and, for part 2, the proof of Theorem 4 in the appendix,
Equations (94)–(100); journal version: Theorems 2 and 3,
Appendix A.1)][lawleyJohnson2023slowest] (not read; unverified). -/
theorem exponential_reference_moments (Q : Measure Ω') [IsProbabilityMeasure Q]
    (E : ℕ → Ω' → ℝ) (hE : ∀ i, Measurable (E i)) (hiE : iIndepFun E Q)
    {r : ℝ} (hr : 0 < r) (hl : ∀ i, HasLaw (E i) (expMeasure r) Q)
    {A : ℝ} (_hA : 0 < A) {k n : ℕ} (hk : k < n) :
    let Z := fun ω => slowestOrderStatistic E k n ω + log A / r
    let V := fun i : ℕ => ∑' j : ℕ, (((j + (i + 1) : ℕ) : ℝ) ^ 2)⁻¹
    (∫ ω, Z ω ∂Q) = ((harmonic n : ℝ) - harmonic k + log A) / r ∧
      variance Z Q = (V k - V n) / r ^ 2 := by
  intro Z V
  have hmean (j : ℕ) (hj : k < j) : (∫ t in Set.Ioi 0, U k j t) =
      (harmonic j : ℝ) - harmonic k := by
    have h := (exp_layer hE hiE hr hl hj 0).2.symm
    simpa only [Nat.cast_zero, zero_add, pow_zero, pow_one, one_mul, mul_one, integral_const_mul,
      exp_mean hE hiE hr hl hj, mul_div_cancel₀ _ hr.ne'] using h
  have h₁ := exp_mean hE hiE hr hl hk
  obtain ⟨hi, h₂⟩ := exp_layer hE hiE hr hl hk 1
  norm_num only [Nat.cast_one, one_add_one_eq_two, pow_one] at h₂
  have hZ : MemLp (fun ω => r * slowestOrderStatistic E k n ω) 2 Q :=
    (memLp_two_iff_integrable_sq
      ((measurable_slowestOrderStatistic hE k n).const_mul r).aestronglyMeasurable).mpr hi
  constructor
  · have hi' : Integrable (slowestOrderStatistic E k n) Q := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] using
        (hZ.integrable (by norm_num)).const_mul r⁻¹
    unfold Z
    rw [integral_add hi' (integrable_const _), h₁, integral_const, probReal_univ, one_smul,
      add_div]
  · have hv := variance_eq_sub hZ
    simp only [variance_const_mul, Pi.pow_apply, h₂, U_second hk.le hmean, integral_const_mul,
      h₁, mul_div_cancel₀ _ hr.ne', add_sub_cancel_right] at hv
    unfold Z
    rw [variance_add_const (measurable_slowestOrderStatistic hE k n).aestronglyMeasurable,
      eq_div_iff (pow_ne_zero _ hr.ne'), mul_comm]
    exact hv

private theorem exp_exact {E : ℕ → Ω' → ℝ} (hE : ∀ i, Measurable (E i))
    (hiE : iIndepFun E Q) (hl : ∀ i, HasLaw (E i) (expMeasure 1) Q)
    {k n : ℕ} (hk : k < n) :
    (∫ ω, slowestOrderStatistic E k n ω ∂Q) = (harmonic n : ℝ) - harmonic k ∧
    variance (slowestOrderStatistic E k n) Q = psi k - psi n := by
  simpa only [log_one, div_one, one_pow, add_zero, psi] using
    exponential_reference_moments Q E hE hiE one_pos hl one_pos hk

private theorem centered_stats {τ : ℕ → Ω → ℝ} (hτ : ∀ i, Measurable (τ i))
    (hi : iIndepFun τ P) (hd : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hp : ∀ᵐ ω ∂P, 0 < τ 0 ω) {E : ℕ → Ω' → ℝ} (hE : ∀ i, Measurable (E i))
    (hiE : iIndepFun E Q) (hl : ∀ i, HasLaw (E i) (expMeasure 1) Q)
    {r A p : ℝ} (hr : 0 < r) (hA : 0 < A)
    (h : tail P (τ 0) ~[atTop] (fun t => A * (r * t) ^ (-p) * exp (-r * t)))
    {b : ℕ → ℝ} (hb : Tendsto (fun n => b n - referenceCenter A p n) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => r * (∫ ω, slowestOrderStatistic τ k n ω ∂P) - b n) atTop
        (𝓝 (∫ ω, logArrival E k ω ∂Q)) ∧
    Tendsto (fun n => r ^ 2 * variance (slowestOrderStatistic τ k n) P) atTop
        (𝓝 (variance (logArrival E k) Q)) := by
  let X (n : ℕ) (ω : Ω) := r * slowestOrderStatistic τ k n ω - b n
  have hm (n : ℕ) := (measurable_slowestOrderStatistic hτ k n).const_mul r
  have h₁ : Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 (∫ ω, logArrival E k ω ∂Q)) := by
    simpa only [pow_one] using (centered_limit hτ hi hd hp hE hiE hl hr hA h hb k 1).2
  obtain ⟨hi₂, h₂⟩ := centered_limit hτ hi hd hp hE hiE hl hr hA h hb k 2
  constructor
  · apply h₁.congr
    intro n
    have hi' : Integrable (fun ω => r * slowestOrderStatistic τ k n ω) P := by
      simpa only [sub_zero, pow_one] using centered_int hτ hi hd hp hr hA h 0 k n 1
    unfold X
    rw [integral_sub hi' (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  · have hy := (memLp_two_iff_integrable_sq (measurable_logArrival hE k).aestronglyMeasurable).mpr
      hi₂
    rw [variance_eq_sub hy]
    apply (h₂.sub (h₁.pow 2)).congr
    intro n
    have hx : MemLp (X n) 2 P := (memLp_two_iff_integrable_sq
      ((hm n).sub_const _).aestronglyMeasurable).mpr (centered_int hτ hi hd hp hr hA h _ k n 2)
    rw [← variance_const_mul, ← variance_sub_const (hm n).aestronglyMeasurable (b n)]
    exact (variance_eq_sub hx).symm

private theorem arrival_stats {E : ℕ → Ω' → ℝ} (hE : ∀ i, Measurable (E i))
    (hiE : iIndepFun E Q) (hl : ∀ i, HasLaw (E i) (expMeasure 1) Q) (k : ℕ) :
    (∫ ω, logArrival E k ω ∂Q) = eulerMascheroniConstant - harmonic k ∧
      variance (logArrival E k) Q = psi k := by
  have hb : Tendsto (fun n : ℕ => log n - referenceCenter 1 0 n) atTop (𝓝 0) := by
    simp [referenceCenter]
  obtain ⟨hm, hv⟩ := centered_stats hE hiE (fun i => (hl i).identDistrib (hl 0))
    (exp_positive hl) hE hiE hl one_pos one_pos (exp_tail_equiv hl) hb k
  constructor
  · apply tendsto_nhds_unique hm
    apply (tendsto_harmonic_sub_log.sub_const (harmonic k : ℝ)).congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [(exp_exact hE hiE hl hn).1]; ring
  · apply tendsto_nhds_unique hv
    have h := psi_zero.const_sub (psi k)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [(exp_exact hE hiE hl hn).2, one_pow, one_mul]

/-! ## Centering and the coefficient of variation -/

private theorem log_center {A : ℝ} (hA : 0 < A) (p : ℝ) :
    Tendsto (fun n : ℕ => log n - p * log (log n) + log A - referenceCenter A p n)
      atTop (𝓝 0) := by
  have h := (tendsto_log_comp_add_sub_log (log A)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht := (tendsto_logCenter_sub_referenceCenter A p hA).add (h.const_mul p)
  rw [mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, log_mul hA.ne' (by positivity : (n : ℝ) ≠ 0),
    add_comm (log A) (log n)]
  ring

private theorem mean_ratio {F : ℕ → ℝ} {p a c : ℝ}
    (h : Tendsto (fun n : ℕ => F n - (log n - p * log (log n) + a)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => F n / log n) atTop (𝓝 1) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht
  have hs := ((h.div_atTop ht).sub (hl.const_mul p)).add (ht.const_div_atTop a)
  have hu := hs.add_const 1
  rw [mul_zero, sub_zero, zero_add, zero_add] at hu
  apply hu.congr'
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  change 0 < log (n : ℝ) at hn
  simp only [Function.comp_apply]
  field_simp
  ring

private theorem cv_equiv {F G : ℕ → ℝ} {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hm : Tendsto (fun n : ℕ => r * F n / log n) atTop (𝓝 1))
    (hs : Tendsto (fun n => r ^ 2 * G n) atTop (𝓝 v)) :
    (fun n => √(G n) / F n) ~[atTop] (fun n => √v / log n) ∧
      Tendsto (fun n => √(G n) / F n) atTop (𝓝 0) := by
  have h : (fun n => √(G n) / F n) ~[atTop] (fun n => √v / log n) := by
    apply isEquivalent_of_tendsto_one
    have ht := (hs.sqrt.div hm one_ne_zero).div_const (√v)
    rw [div_one, div_self (Real.sqrt_pos.mpr hv).ne'] at ht
    apply ht.congr
    intro n
    simp only [Pi.div_apply, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le,
      div_eq_mul_inv, mul_inv_rev, inv_inv]
    field_simp
  exact ⟨h, h.symm.tendsto_nhds ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop _)⟩

/-- **Moments of the slowest first-passage times under exponential decay.** Let the `τ i`
be measurable independent copies of a positive finite passage time whose survival probability
is asymptotic to `A (r t)^(-p) exp(-r t)`, with `A` and `r` positive and `p` real. For fixed
`k`, `T n` is the `(k+1)`-st largest of the first `n` times, or zero when `n ≤ k`. Let `Y`
be minus the logarithm of the sum of `k+1` independent unit-rate exponentials.

For every `b` with `b n - referenceCenter A p n` tending to zero, all positive integer
moments of `r T n - b n` are finite and converge to the corresponding finite moments of
`Y`. The even powers are uniformly integrable. The mean of `Y` is Euler's constant minus
`Hₖ`, and its variance `V` is the sum of reciprocal squares starting at `k+1`. The mean of
`T n` differs from `(log n - p log(log n) + log A + γ - Hₖ) / r` by a term tending to zero.
Its variance tends to `V / r²`, and the coefficient of variation is asymptotic to
`√V / log n` and tends to zero.

Source: [S. D. Lawley and J. Johnson, *Slowest first passage times, redundancy, and menopause
timing* (arXiv v2: Theorems 2 and 4 and, for part 2, the proof of Theorem 4 in the appendix,
Equations (94)–(100); journal version: Theorems 2 and 3,
Appendix A.1)][lawleyJohnson2023slowest] (not read; unverified). -/
theorem slowest_firstPassage_moments
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (τ : ℕ → Ω → ℝ) (hτ : ∀ i, Measurable (τ i))
    (hi : iIndepFun τ P) (hd : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hp : ∀ᵐ ω ∂P, 0 < τ 0 ω) (E : ℕ → Ω' → ℝ) (hE : ∀ i, Measurable (E i))
    (hiE : iIndepFun E Q) (hl : ∀ i, HasLaw (E i) (expMeasure 1) Q)
    (A r p : ℝ) (hA : 0 < A) (hr : 0 < r)
    (h : (fun t => P.real {ω | t < τ 0 ω}) ~[atTop]
      (fun t => A * (r * t) ^ (-p) * exp (-r * t))) (k : ℕ) :
    let T := slowestOrderStatistic τ k
    let Y := logArrival E k
    let V := ∑' j : ℕ, (((j + (k + 1) : ℕ) : ℝ) ^ 2)⁻¹
    let F := fun n => ∫ ω, T n ω ∂P
    let G := fun n => variance (T n) P
    (∀ b : ℕ → ℝ, Tendsto (fun n => b n - referenceCenter A p n) atTop (𝓝 0) →
      ∀ m : ℕ, 1 ≤ m →
        (∀ n, Integrable (fun ω => (r * T n ω - b n) ^ m) P) ∧
        Integrable (fun ω => Y ω ^ m) Q ∧
        Tendsto (fun n => ∫ ω, (r * T n ω - b n) ^ m ∂P) atTop (𝓝 (∫ ω, Y ω ^ m ∂Q)) ∧
        UniformIntegrable (fun n ω => (r * T n ω - b n) ^ (2 * m)) 1 P) ∧
    (∫ ω, Y ω ∂Q) = eulerMascheroniConstant - harmonic k ∧ variance Y Q = V ∧
    Tendsto (fun n => F n - (log n - p * log (log n) + log A + eulerMascheroniConstant -
      harmonic k) / r) atTop (𝓝 0) ∧
    Tendsto G atTop (𝓝 (V / r ^ 2)) ∧
    (fun n => √(G n) / F n) ~[atTop] (fun n => √V / log n) ∧
    Tendsto (fun n => √(G n) / F n) atTop (𝓝 0) := by
  intro T Y V F G
  have htail : tail P (τ 0) ~[atTop] (fun t => A * (r * t) ^ (-p) * exp (-r * t)) := h
  obtain ⟨hY, hV⟩ := arrival_stats hE hiE hl k
  obtain ⟨hm, hs⟩ := centered_stats hτ hi hd hp hE hiE hl hr hA htail (log_center hA p) k
  rw [hY] at hm
  rw [hV] at hs
  refine ⟨?_, hY, hV, ?_, ?_, cv_equiv (F := F) (G := G) hr (psi_pos k) (mean_ratio hm) hs⟩
  · intro b hb m _
    have hi' := fun n j => centered_int hτ hi hd hp hr hA htail (b n) k n j
    have hl' := centered_limit hτ hi hd hp hE hiE hl hr hA htail hb k
    exact ⟨fun n => hi' n m, (hl' m).1, (hl' m).2,
      uniform_powers (fun n => ((measurable_slowestOrderStatistic hτ k n).const_mul r).sub_const
        (b n)) hi' (fun j => ⟨_, (hl' j).2⟩) (2 * m)⟩
  · have ht := ((hm.sub_const (eulerMascheroniConstant - harmonic k)).div_const r)
    rw [sub_self, zero_div] at ht
    apply ht.congr
    intro n
    unfold F T
    field_simp
    ring
  · apply (hs.div_const (r ^ 2)).congr
    exact fun _ => mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')

/-! ## Harmonic expansions under a spectral gap -/

private theorem gap_equiv {S : ℝ → ℝ} {A r β : ℝ} (hA : 0 < A) (hβ : r < β)
    (hgap : (fun t => S t - A * exp (-r * t)) =O[atTop] (fun t => exp (-β * t))) :
    S ~[atTop] (fun t => A * (r * t) ^ (-(0 : ℝ)) * exp (-r * t)) := by
  simp only [neg_zero, rpow_zero, mul_one]
  have h : (fun t => exp (-β * t)) =o[atTop] (fun t => exp (-r * t)) := by
    apply (isLittleO_iff_tendsto (fun _ he => ((exp_pos _).ne' he).elim)).mpr
    apply (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
      (sub_pos.mpr hβ))).congr
    intro t
    rw [← exp_sub]
    simp only [Function.comp_apply, id_eq]
    congr 1; ring
  exact hgap.trans_isLittleO (h.const_mul_right hA.ne')

private theorem variance_error {X : ℕ → Ω → ℝ} {Y : ℕ → Ω' → ℝ} {w : ℕ → ℝ}
    (hX : ∀ n, MemLp (X n) 2 P) (hY : ∀ n, MemLp (Y n) 2 Q)
    (hm : (fun n => (∫ ω, X n ω ∂P) - ∫ ω, Y n ω ∂Q) =O[atTop] w)
    (hs : (fun n => (∫ ω, X n ω ^ 2 ∂P) - ∫ ω, Y n ω ^ 2 ∂Q) =O[atTop] w)
    (hw : Tendsto w atTop (𝓝 0)) {c : ℝ}
    (hy : Tendsto (fun n => ∫ ω, Y n ω ∂Q) atTop (𝓝 c)) :
    (fun n => variance (X n) P - variance (Y n) Q) =O[atTop] w := by
  have hadd : Tendsto (fun n => (∫ ω, X n ω ∂P) + ∫ ω, Y n ω ∂Q) atTop (𝓝 (0 + (c + c))) := by
    apply ((hm.trans_tendsto hw).add (hy.add hy)).congr
    intro n; ring
  have hsq := hm.mul (hadd.isBigO_one ℝ)
  simp only [mul_one] at hsq
  apply (hs.sub hsq).congr_left
  intro n
  rw [variance_eq_sub (hX n), variance_eq_sub (hY n)]
  simp only [Pi.pow_apply]
  ring

private theorem spectral_stats {τ : ℕ → Ω → ℝ} (hτ : ∀ i, Measurable (τ i))
    (hi : iIndepFun τ P) (hd : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hp : ∀ᵐ ω ∂P, 0 < τ 0 ω) {E : ℕ → Ω' → ℝ} (hE : ∀ i, Measurable (E i))
    (hiE : iIndepFun E Q) (hl : ∀ i, HasLaw (E i) (expMeasure 1) Q)
    {r β A : ℝ} (hr : 0 < r) (hβ : r < β) (hA : 0 < A)
    (hgap : (fun t => tail P (τ 0) t - A * exp (-r * t)) =O[atTop] (fun t => exp (-β * t)))
    (k : ℕ) :
    (fun n => (∫ ω, slowestOrderStatistic τ k n ω ∂P) -
      ((harmonic n : ℝ) - harmonic k + log A) / r) =O[atTop]
        (fun n => (n : ℝ) ^ (-(β / r - 1))) ∧
    (fun n => variance (slowestOrderStatistic τ k n) P - (psi k - psi n) / r ^ 2) =O[atTop]
        (fun n => (n : ℝ) ^ (-(β / r - 1))) := by
  let X (n : ℕ) (ω : Ω) := r * slowestOrderStatistic τ k n ω - (log n + log A)
  let Y (n : ℕ) (ω : Ω') := slowestOrderStatistic E k n ω - log n
  have hmX (n : ℕ) : Measurable (X n) :=
    ((measurable_slowestOrderStatistic hτ _ _).const_mul r).sub_const _
  have hmY (n : ℕ) : Measurable (Y n) := (measurable_slowestOrderStatistic hE _ _).sub_const _
  have hid := fun i => (hl i).identDistrib (hl 0)
  have hpos := exp_positive hl
  have heq := gap_equiv hA hβ hgap
  have he := exp_tail_equiv hl
  have hXi := centered_int hτ hi hd hp hr hA heq
  have hYi := centered_int hE hiE hid hpos one_pos one_pos he
  have hX (n : ℕ) : MemLp (X n) 2 P :=
    (memLp_two_iff_integrable_sq (hmX n).aestronglyMeasurable).mpr (hXi _ k n 2)
  have hY (n : ℕ) : MemLp (Y n) 2 Q := by
    apply (memLp_two_iff_integrable_sq (hmY n).aestronglyMeasurable).mpr
    simpa only [one_mul, Y] using hYi (log n) k n 2
  have my (n : ℕ) (hn : k < n) : (∫ ω, Y n ω ∂Q) = (harmonic n : ℝ) - harmonic k - log n := by
    have hi' : Integrable (slowestOrderStatistic E k n) Q := by
      simpa only [one_mul, sub_zero, pow_one] using hYi 0 k n 1
    unfold Y
    rw [integral_sub hi' (integrable_const _), integral_const, probReal_univ, one_smul,
      (exp_exact hE hiE hl hn).1]
  have hy : Tendsto (fun n => ∫ ω, Y n ω ∂Q) atTop (𝓝 (eulerMascheroniConstant - harmonic k)) := by
    apply (tendsto_harmonic_sub_log.sub_const (harmonic k : ℝ)).congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [my n hn]; ring
  obtain ⟨K, _, hD⟩ := spectral_diff hτ hi hd hp hE hiE hl hr hβ hA hgap k
  obtain ⟨M, hM, hS⟩ := survival_decay one_pos one_pos he
  have hbound (m : ℕ) : ∀ᶠ n in atTop, ∀ l, IntegrableOn (layer Q (Y n) l m) (Set.Ioi 0) := by
    filter_upwards [eventually_gt_atTop k] with n hn l
    simpa only [one_mul, Y] using fixed_layers hE hiE hid hpos one_pos hM hS (log n) hn m l
  have h₁ := moment_error hmX hmY hD 0 (hbound 0)
  simp only [zero_add, pow_one] at h₁
  have h₂ := moment_error hmX hmY hD 1 (hbound 1)
  have hw := (tendsto_rpow_neg_atTop (sub_pos.mpr ((one_lt_div hr).mpr hβ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hv := variance_error hX hY h₁ h₂ hw hy
  constructor
  · apply (h₁.const_mul_left r⁻¹).congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop k] with n hn
    have hi' : Integrable (fun ω => r * slowestOrderStatistic τ k n ω) P := by
      simpa only [sub_zero, pow_one] using hXi 0 k n 1
    rw [my n hn]
    unfold X
    rw [integral_sub hi' (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    field_simp
    ring
  · apply (hv.const_mul_left (r ^ 2)⁻¹).congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop k] with n hn
    unfold X Y
    rw [variance_sub_const ((measurable_slowestOrderStatistic hτ k n).const_mul r
        ).aestronglyMeasurable, variance_const_mul,
      variance_sub_const (measurable_slowestOrderStatistic hE k n).aestronglyMeasurable,
      (exp_exact hE hiE hl hn).2]
    field_simp

/-- **Harmonic expansions for the slowest first-passage times with a spectral gap.**
Let the `τ i` be measurable independent copies of a positive finite passage time whose
survival probability differs from `A exp(-r t)` by `O(exp(-β t))`, with `A > 0` and
`β > r > 0`. For fixed `k`, `T n` is the `(k+1)`-st largest of the first `n` times,
or zero for `n ≤ k`. Write `V k` for the reciprocal-square tail starting at `k+1`.

The mean is `(Hₙ - Hₖ + log A) / r` up to `O(n^(-(β/r - 1)))`. The variance is
`(V k - V n) / r²` up to `O(n^(-(β/r - 1)) log n)`.

Source: [S. D. Lawley and J. Johnson, *Slowest first passage times, redundancy, and menopause
timing* (arXiv v2: Theorems 2 and 4 and, for part 2, the proof of Theorem 4 in the appendix,
Equations (94)–(100); journal version: Theorems 2 and 3,
Appendix A.1)][lawleyJohnson2023slowest] (not read; unverified). -/
theorem slowest_firstPassage_spectral_gap
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : ℕ → Ω → ℝ) (hτ : ∀ i, Measurable (τ i))
    (hi : iIndepFun τ P) (hd : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hp : ∀ᵐ ω ∂P, 0 < τ 0 ω) (A r β : ℝ) (hA : 0 < A) (hr : 0 < r) (hβ : r < β)
    (hgap : (fun t => P.real {ω | t < τ 0 ω} - A * exp (-r * t)) =O[atTop]
      (fun t => exp (-β * t))) (k : ℕ) :
    let T := slowestOrderStatistic τ k
    let V := fun i : ℕ => ∑' j : ℕ, (((j + (i + 1) : ℕ) : ℝ) ^ 2)⁻¹
    (fun n => (∫ ω, T n ω ∂P) - ((harmonic n : ℝ) - harmonic k + log A) / r) =O[atTop]
      (fun n => (n : ℝ) ^ (-(β / r - 1))) ∧
    (fun n => variance (T n) P - (V k - V n) / r ^ 2) =O[atTop]
      (fun n => (n : ℝ) ^ (-(β / r - 1)) * log n) := by
  intro T V
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  let Q := Measure.infinitePi fun _ : ℕ => expMeasure 1
  let E (i : ℕ) (ω : ℕ → ℝ) := ω i
  have hE : ∀ i, Measurable (E i) := fun i => measurable_pi_apply i
  have hiE : iIndepFun E Q := iIndepFun_infinitePi (X := fun _ (x : ℝ) => x)
    (fun _ => measurable_id)
  have hl : ∀ i, HasLaw (E i) (expMeasure 1) Q := fun i =>
    ⟨(hE i).aemeasurable, Measure.infinitePi_map_eval _ _⟩
  obtain ⟨hm, hv⟩ := spectral_stats hτ hi hd hp hE hiE hl hr hβ hA hgap k
  refine ⟨hm, hv.trans (IsBigO.of_bound' ?_)⟩
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    ).eventually_ge_atTop 1] with n hn
  rw [norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (hn.trans (le_abs_self _))

end SlowestFirstPassage
