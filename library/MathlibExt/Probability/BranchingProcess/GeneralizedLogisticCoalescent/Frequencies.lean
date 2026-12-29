/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Forest
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Process.IteratedRandomMap
import MathlibExt.Probability.Process.PoissonProcess
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MathlibExt.Probability.Statistics.Sequential.PairedGaussianContrast
import Mathlib.Probability.Martingale.Convergence

/-!
# Conditional one-step bounds for the population jump chain

Under `stepLaw L`, an observation measurable with respect to `stepPast n` is independent of
step `n`. On an event in that same past, a measurable population determined by the observation
can be updated by integrating a nonnegative measurable test over the jump and clock laws.

Let `V i` be an extended nonnegative potential measurable with respect to `stepPast i`, with
finite initial mean under `stepLaw L`. Suppose that on every event in `stepPast i`, the integral
of `V (i + 1)` is at most that of `V i`. Then almost surely there is a real number `c` such
that `(V i ω).toReal` tends to `c` as `i` tends to infinity.
-/

public section

open MeasureTheory Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching

private abbrev Step := (Finset (List ℕ) → Finset (List ℕ)) × ℝ

variable {α : Type*} [MeasurableSpace α] {n : ℕ} {X : Steps → α} {s : Set Steps}

private lemma lintegral_step (L : ℕ → ℕ → ℝ≥0) (hX : Measurable[stepPast n] X)
    {F : α × Step → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (X ω, ω n) ∂stepLaw L =
      ∫⁻ ω, ∫⁻ p, F (X ω, p) ∂JumpHold.stepMeasure (jumpPMF L) ∂stepLaw L := by
  have hi : IndepFun X (fun ω : Steps ↦ ω n) (stepLaw L) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left
      (indep_observationFiltration_comap_eval (JumpHold.stepMeasure (jumpPMF L)) n) hX.comap_le
  have hm := hX.mono (stepPast.le n) le_rfl
  have he : (stepLaw L).map (fun ω ↦ ω n) = JumpHold.stepMeasure (jumpPMF L) :=
    Measure.infinitePi_map_eval _ _
  rw [← lintegral_map hF (hm.prodMk (measurable_pi_apply n)),
    hi.map_prod_eq_prod_map_map hm.aemeasurable (measurable_pi_apply n).aemeasurable, he,
    lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hm]

private lemma setLIntegral_step (L : ℕ → ℕ → ℝ≥0) (hX : Measurable[stepPast n] X)
    (hs : MeasurableSet[stepPast n] s) {F : α × Step → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in s, F (X ω, ω n) ∂stepLaw L =
      ∫⁻ ω in s, ∫⁻ p, F (X ω, p) ∂JumpHold.stepMeasure (jumpPMF L) ∂stepLaw L := by
  let Y := fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω, X ω)
  have hy : Measurable[stepPast n] Y := (measurable_const.indicator hs).prodMk hX
  let G := fun q : (ℝ≥0∞ × α) × Step ↦ q.1.1 * F (q.1.2, q.2)
  have hg : Measurable G := measurable_fst.fst.mul
    (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  rw [← lintegral_indicator (stepPast.le _ _ hs), ← lintegral_indicator (stepPast.le _ _ hs)]
  refine Eq.trans ?_ ((lintegral_step L hy hg).trans ?_)
  · exact lintegral_congr fun ω ↦ by by_cases h : ω ∈ s <;> simp [G, Y, h]
  · exact lintegral_congr fun ω ↦ by by_cases h : ω ∈ s <;> simp [G, Y, h]

/-- Under `stepLaw L`, let the observation `X` and event `s` be measurable with respect to
`stepPast n`. For a measurable population map `A` and a jointly measurable extended nonnegative
test `F`, integrate the step-`n` update of `A (X ω)` on `s` by first integrating over the unit
exponential clock and the jump law from that population. -/
lemma setLIntegral_next (L : ℕ → ℕ → ℝ≥0) (hX : Measurable[stepPast n] X)
    (hs : MeasurableSet[stepPast n] s) {A : α → Finset (List ℕ)} (hA : Measurable A)
    {F : α → Finset (List ℕ) → ℝ → ℝ≥0∞} (hF : Measurable fun p : α × Finset (List ℕ) × ℝ ↦
      F p.1 p.2.1 p.2.2) :
    ∫⁻ ω in s, F (X ω) ((ω n).1 (A (X ω))) (ω n).2 ∂stepLaw L =
      ∫⁻ ω in s, ∫⁻ B, ∫⁻ e, F (X ω) B e ∂expMeasure 1
        ∂(jumpPMF L (A (X ω))).toMeasure ∂stepLaw L := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have he : Measurable fun p : Finset (List ℕ) × (Finset (List ℕ) → Finset (List ℕ)) ↦
      p.2 p.1 := measurable_from_prod_countable_right fun a ↦ measurable_pi_apply a
  let G := fun p : α × Step ↦ F p.1 (p.2.1 (A p.1)) p.2.2
  have hg : Measurable G := hF.comp (measurable_fst.prodMk
    ((he.comp ((hA.comp measurable_fst).prodMk measurable_snd.fst)).prodMk measurable_snd.snd))
  refine (setLIntegral_step L hX hs hg).trans (lintegral_congr fun ω ↦ ?_)
  have hm : Measurable (fun p : Finset (List ℕ) × ℝ ↦ F (X ω) p.1 p.2) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hx := (measurable_pi_apply (A (X ω)) (X := fun _ ↦ Finset (List ℕ))).prodMap
    (measurable_id (α := ℝ))
  refine (lintegral_map (μ := JumpHold.stepMeasure (jumpPMF L)) hm hx).symm.trans ?_
  rw [JumpHold.stepMeasure, ← Measure.map_prod_map _ _
    (measurable_pi_apply _) measurable_id, Measure.infinitePi_map_eval, Measure.map_id,
    lintegral_prod _ hm.aemeasurable]

/-- Under `stepLaw L`, suppose each extended nonnegative `V i` is `stepPast i`-measurable,
`V 0` has finite mean, and on every `stepPast i`-measurable event the integral of `V (i + 1)`
is at most that of `V i`. Then for almost every `ω` there exists a real number `c` such that
`(V i ω).toReal` converges to `c` as `i` tends to infinity. -/
theorem ae_tendsto_potential {L : ℕ → ℕ → ℝ≥0} {V : ℕ → Steps → ℝ≥0∞}
    (hm : ∀ i, Measurable[stepPast i] (V i)) (h0 : ∫⁻ ω, V 0 ω ∂stepLaw L ≠ ∞)
    (hs : ∀ i s, MeasurableSet[stepPast i] s →
      ∫⁻ ω in s, V (i + 1) ω ∂stepLaw L ≤ ∫⁻ ω in s, V i ω ∂stepLaw L) :
    ∀ᵐ ω ∂stepLaw L, ∃ c : ℝ, Tendsto (fun i ↦ (V i ω).toReal) atTop (𝓝 c) := by
  have hle (n : ℕ) : ∫⁻ ω, V n ω ∂stepLaw L ≤ ∫⁻ ω, V 0 ω ∂stepLaw L := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact le_trans (by simpa using hs n Set.univ MeasurableSet.univ) ih
  have hf (n) := ne_top_of_le_ne_top h0 (hle n)
  have hV (n) := (hm n).mono (stepPast.le n) le_rfl
  let Y (n : ℕ) (ω : Steps) := (V n ω).toReal
  have hY : Supermartingale Y stepPast (stepLaw L) := by
    refine supermartingale_of_setIntegral_succ_le
      (fun i ↦ (hm i).ennreal_toReal.stronglyMeasurable)
      (fun i ↦ integrable_toReal_of_lintegral_ne_top (hV i).aemeasurable (hf i)) ?_
    intro i s h
    have hfin (k) := ne_top_of_le_ne_top (hf k) (setLIntegral_le_lintegral s (V k))
    unfold Y
    rw [integral_toReal (hV _).aemeasurable (ae_lt_top (hV _) (hfin _)),
      integral_toReal (hV _).aemeasurable (ae_lt_top (hV _) (hfin _))]
    exact ENNReal.toReal_mono (hfin i) (hs i s h)
  have hb : ⨆ n, eLpNorm ((-Y) n) 1 (stepLaw L) < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (lt_top_iff_ne_top.mpr h0)
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm
      (hV n).ennreal_toReal.aestronglyMeasurable]
    refine le_trans (lintegral_mono fun ω ↦ ?_) (hle n)
    simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  filter_upwards [hY.neg.exists_ae_tendsto_of_bdd hb] with ω hω
  obtain ⟨c, hc⟩ := hω
  exact ⟨-c, by simpa [Y] using hc.neg⟩

/-! ## Quadratic bounds in the offspring increment -/

variable {ρ : ℕ → ℝ≥0} {L : ℕ → ℕ → ℝ≥0} {A : Finset (List ℕ)}

/-- A finite second moment of the offspring rates implies a finite first moment. -/
lemma firstMoment_ne_top (hc : ∑' i : ℕ, (i : ℝ≥0∞) ^ 2 * ρ i ≠ ∞) :
    ∑' i : ℕ, (i : ℝ≥0∞) * ρ i ≠ ∞ := by
  refine ne_top_of_le_ne_top hc (tsum_le_tsum fun i ↦ mul_le_mul_left ?_ _)
  exact_mod_cast (show i ≤ i ^ 2 by nlinarith)

/-- If the event rate is finite, the real offspring rates sum to its real value. -/
lemma hasSum_eventRate (h : eventRate ρ ≠ ∞) :
    HasSum (fun i ↦ (ρ i : ℝ)) (eventRate ρ).toReal := by
  have hs := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp h
  simpa [eventRate, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.coe_ne_top)] using hs.hasSum

/-- If the offspring rates have finite first moment, their real values weighted by
the population increment `i - 1` sum to the growth rate. -/
lemma hasSum_growthRate (h : ∑' i : ℕ, (i : ℝ≥0∞) * ρ i ≠ ∞) :
    HasSum (fun i : ℕ ↦ ((i : ℝ) - 1) * ρ i) (growthRate ρ) := by
  have hs : Summable (fun i : ℕ ↦ (i : ℝ) * ρ i) := by
    simpa using ENNReal.summable_toReal h
  have ht := hs.sub (hasSum_eventRate (eventRate_ne_top h)).summable
  simp only [growthRate, sub_mul, one_mul]
  exact ht.hasSum

/-- For rates of finite second moment, the sum weighted by the squared increment
`(i - 1)²` equals the second moment minus twice the growth rate minus the event rate. -/
lemma hasSum_increment_sq (hc : ∑' i : ℕ, (i : ℝ≥0∞) ^ 2 * ρ i ≠ ∞) :
    HasSum (fun i : ℕ ↦ ((i : ℝ) - 1) ^ 2 * ρ i)
      ((∑' i : ℕ, (i : ℝ≥0∞) ^ 2 * ρ i).toReal - 2 * growthRate ρ - (eventRate ρ).toReal) := by
  have hs := ENNReal.summable_toReal hc
  have he := hasSum_eventRate (eventRate_ne_top (firstMoment_ne_top hc))
  have hg := hasSum_growthRate (firstMoment_ne_top hc)
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ by finiteness)]
  refine ((hs.hasSum.sub (hg.mul_left 2)).sub he).congr_fun fun i ↦ ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.coe_toReal]
  ring

/-- Suppose `A` is active under `L` and its offspring rates have finite second moment.
At each positive-rate count `j`, suppose the mean of `f` over possible parents is bounded
by `v + w (j - 1) + y (j - 1)²` minus `z` when `j = k`, with the adjusted bound nonnegative.
If the rate-weighted sum of these bounds is at most the event rate times `b`, then the
one-jump integral of `f` is at most `ENNReal.ofReal b`. -/
theorem lintegral_jump_le (ha : IsActive L A)
    (hc : ∑' i : ℕ, (i : ℝ≥0∞) ^ 2 * L A.card i ≠ ∞)
    {f : Finset (List ℕ) → ℝ≥0∞} {b : ℝ} (v w y z : ℝ) (k : ℕ)
    (hs : v * (eventRate (L A.card)).toReal + w * growthRate (L A.card) +
      y * ((∑' i : ℕ, (i : ℝ≥0∞) ^ 2 * L A.card i).toReal -
        2 * growthRate (L A.card) - (eventRate (L A.card)).toReal) - z * L A.card k ≤
      (eventRate (L A.card)).toReal * b)
    (hf : ∀ j : ℕ, L A.card j ≠ 0 →
      let a := v + w * (j - 1 : ℝ) + y * (j - 1 : ℝ) ^ 2 - if j = k then z else 0
      0 ≤ a ∧ ∑ u ∈ A, f (replace A u j) ≤ A.card * ENNReal.ofReal a) :
    ∫⁻ B, f B ∂(jumpPMF L A).toMeasure ≤ ENNReal.ofReal b := by
  let a := fun j : ℕ ↦ v + w * (j - 1 : ℝ) + y * (j - 1 : ℝ) ^ 2 - if j = k then z else 0
  have he := hasSum_eventRate ha.2.2
  have hg := hasSum_growthRate (firstMoment_ne_top hc)
  have hq := hasSum_increment_sq hc
  have ht := (((he.mul_left v).add (hg.mul_left w)).add (hq.mul_left y)).sub
    (hasSum_ite_eq k (z * L A.card k))
  have ht' := ht.congr_fun (g := fun i ↦ a i * L A.card i) (by
    intro i
    unfold a
    by_cases e : i = k
    · subst i
      simp only [↓reduceIte]
      ring
    · simp only [e, ↓reduceIte]
      ring)
  have hn (i : ℕ) : 0 ≤ a i * L A.card i := by
    by_cases hi : L A.card i = 0
    · simp [hi]
    exact mul_nonneg (hf i hi).1 (NNReal.coe_nonneg _)
  have hd : ∑' i, ENNReal.ofReal (a i * L A.card i) ≤
      eventRate (L A.card) * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hn ht'.summable, ht'.tsum_eq]
    simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha.2.2] using
      ENNReal.ofReal_le_ofReal hs
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (holdRate_pos L A))
      ENNReal.ofReal_ne_top, holdRate_mul_lintegral ha, holdRate_of_isActive ha,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal ha.2.2,
    mul_assoc, ← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
  refine le_trans ?_ (mul_le_mul_right hd (A.card : ℝ≥0∞))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j ↦ ?_
  rw [← Finset.sum_mul, ENNReal.ofReal_mul' (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    ← mul_assoc]
  by_cases hj : L A.card j = 0
  · simp [hj]
  exact mul_le_mul_left (hf j hj).2 _

/-! ## Two potentials for the intrinsic clock

Write `Z = log n - g t`. The difference of the potentials at `a = 2` and `a = 1` is the
normalized size `exp Z`. The term `-Z` prevents a zero limit and `S` records the sum of
squared waits, so that convergence at jumps gives convergence in continuous time.
-/

private noncomputable def potential (g K a n t S : ℝ) :=
  a * Real.exp (-(g * t)) * n + (-Real.log n + g * t + K / n + S)

private lemma potential_ge {g K a n t S : ℝ} (ha : 1 ≤ a) (hK : 0 ≤ K) (hn : 0 < n) :
    S ≤ potential g K a n t S := by
  have h := Real.add_one_le_exp (Real.log n + -(g * t))
  rw [Real.exp_add, Real.exp_log hn] at h
  unfold potential
  nlinarith [div_nonneg hK hn.le, mul_nonneg (sub_nonneg.mpr ha)
    (mul_pos (Real.exp_pos (-(g * t))) hn).le]

private noncomputable def clockMean (g K a n t S q : ℝ) :=
  a * Real.exp (-(g * t)) * n * (q / (q + g)) + (-Real.log n + g * t + K / n + S) +
    g / q + 2 / q ^ 2

private lemma lintegral_potential {g K a n t S q : ℝ} (hg : 0 < g) (hq : 0 < q)
    (hn : 0 < n) (ha : 1 ≤ a) (hK : 0 ≤ K) (hS : 0 ≤ S) :
    0 ≤ clockMean g K a n t S q ∧
    (∫⁻ e, ENNReal.ofReal (potential g K a n (t + e / q) (S + (e / q) ^ 2)) ∂expMeasure 1) =
      ENNReal.ofReal (clockMean g K a n t S q) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let f := fun e : ℝ ↦ potential g K a n (t + e / q) (S + (e / q) ^ 2)
  have hf (e) : 0 ≤ f e := (add_nonneg hS (sq_nonneg _)).trans (potential_ge ha hK hn)
  let c := a * Real.exp (-(g * t)) * n
  let d := -Real.log n + g * t + K / n + S
  have he : f = fun e : ℝ ↦ c * Real.exp (-(g * (e / q))) + d + g / q * e + e ^ 2 / q ^ 2 := by
    funext e
    unfold f potential c d
    rw [mul_add g t, neg_add, Real.exp_add]
    ring
  obtain ⟨hi, hi'⟩ := integral_discount_clock hq hg
  have h₁ := hi.const_mul c
  have h₂ := integrable_const (μ := expMeasure 1) d
  have h₃ : Integrable (fun e : ℝ ↦ g / q * e) (expMeasure 1) :=
    (integrable_id_expMeasure one_pos).const_mul (g / q)
  have h₁₂ : Integrable (fun e ↦ c * Real.exp (-(g * (e / q))) + d) (expMeasure 1) :=
    h₁.add h₂
  have h₁₂₃ : Integrable (fun e ↦ c * Real.exp (-(g * (e / q))) + d + g / q * e)
      (expMeasure 1) := h₁₂.add h₃
  have h₄ := (integrable_pow_expMeasure one_pos 2).div_const (q ^ 2)
  have hint : Integrable f (expMeasure 1) := by
    rw [he]
    exact h₁₂₃.add h₄
  have hval : ∫ e, f e ∂expMeasure 1 = clockMean g K a n t S q := by
    simp only [he]
    rw [integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂,
      integral_const_mul, hi', integral_const, integral_const_mul,
      integral_id_expMeasure one_pos, integral_div, integral_sq_expMeasure one_pos]
    simp [clockMean, c, d]
  rw [← hval, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf)]
  exact ⟨integral_nonneg hf, rfl⟩

private lemma log_bound {n D : ℝ} (hn : 0 < n) (hd : 0 ≤ D) :
    Real.log n - Real.log (n + D) ≤ -D / n + 1 / n ^ 2 * D ^ 2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hn (add_pos_of_pos_of_nonneg hn hd))
  rw [Real.log_div hn.ne' (by positivity)] at h
  refine h.trans ?_
  field_simp
  nlinarith [pow_nonneg hd 3]

private lemma reciprocal_bound {n D K : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ D) (hk : 0 ≤ K) :
    K / (n + D) ≤ K / n - K / (2 * n ^ 2) := by
  have hp : 0 < n := by linarith
  have hp' : 0 < D := by linarith
  have h : 1 / (n + D) ≤ 1 / n - 1 / (2 * n ^ 2) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hd)]
  convert mul_le_mul_of_nonneg_left h hk using 1 <;> ring

private noncomputable def slope (g a n t R : ℝ) :=
  a * Real.exp (-(g * t)) * (n * R / (n * R + g)) - 1 / n

private lemma clockMean_le {g K a t S n R : ℝ} (hg : 0 < g) (hR : 0 < R) (hn : 1 ≤ n)
    (hK : 0 ≤ K) {j k : ℕ} (hj : 1 ≤ j) (hk : 2 ≤ k) :
    clockMean g K a (n + (j - 1 : ℝ)) t S (n * R) ≤
      potential g K a n t S - slope g a n t R * g / R + 2 / (n * R) ^ 2 +
        slope g a n t R * (j - 1 : ℝ) + 1 / n ^ 2 * (j - 1 : ℝ) ^ 2 -
        if j = k then K / (2 * n ^ 2) else 0 := by
  have hp : 0 < n := by linarith
  have hd : 0 ≤ (j : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hj)
  have hrec : K / (n + (j - 1 : ℝ)) ≤ K / n -
      if j = k then K / (2 * n ^ 2) else 0 := by
    split_ifs with he
    · subst j
      have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
      exact reciprocal_bound hn (by linarith) hK
    · rw [sub_zero]
      exact div_le_div_of_nonneg_left hK hp (le_add_of_nonneg_right hd)
  have hc : a * Real.exp (-(g * t)) * (n + (j - 1 : ℝ)) * (n * R / (n * R + g)) +
      g / (n * R) = a * Real.exp (-(g * t)) * n - slope g a n t R * g / R +
        slope g a n t R * (j - 1 : ℝ) + (j - 1 : ℝ) / n := by
    unfold slope
    field_simp
    ring
  unfold clockMean potential
  have hl := log_bound hp hd
  rw [neg_div] at hl
  linarith only [hl, hrec, hc]

private lemma drift_algebra {n R g K C p : ℝ} (hn : 0 < n) (hr : 0 < R) (hg : 0 < g)
    (hk : C + 2 / R ≤ K / 2 * p) (V w : ℝ) :
    (V - w * g / R + 2 / (n * R) ^ 2) * R + w * g +
      1 / n ^ 2 * (C - 2 * g - R) - K / (2 * n ^ 2) * p ≤ R * V := by
  have haux : C - 2 * g - R + 2 / R - K / 2 * p ≤ 0 := by linarith
  have he : (V - w * g / R + 2 / (n * R) ^ 2) * R + w * g +
      1 / n ^ 2 * (C - 2 * g - R) - K / (2 * n ^ 2) * p =
        R * V + (C - 2 * g - R + 2 / R - K / 2 * p) / n ^ 2 := by
    field_simp
    ring
  rw [he]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg haux (sq_nonneg _))

namespace IsGeneralizedLogistic

variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0} (h : IsGeneralizedLogistic Λ ρ T)
include h

private lemma exists_growth_mark : ∃ k : ℕ, 2 ≤ k ∧ ρ k ≠ 0 := by
  by_contra! he
  apply h.growthRate_pos.not_ge
  refine tsum_nonpos fun i ↦ ?_
  by_cases hi : 2 ≤ i
  · simp [he i hi]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast (show i ≤ 1 by omega)))
    (ρ i).coe_nonneg

private lemma intrinsic_drift :
    let L := fun _ : ℕ ↦ ρ
    let g := growthRate ρ
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, 1 ≤ a → ∀ A : Finset (List ℕ), A.Nonempty →
      IsAntichain (@List.IsPrefix ℕ) ↑A → ∀ t S : ℝ, 0 ≤ S →
      (∫⁻ B, ∫⁻ e, ENNReal.ofReal (potential g K a B.card (t + e / holdRate L A)
        (S + (e / holdRate L A) ^ 2)) ∂expMeasure 1 ∂(jumpPMF L A).toMeasure) ≤
        ENNReal.ofReal (potential g K a A.card t S) := by
  intro L g
  let R := (eventRate ρ).toReal
  have hR : 0 < R := ENNReal.toReal_pos (eventRate_ne_zero h.growthRate_pos)
    (eventRate_ne_top h.tsum_mul_ne_top)
  obtain ⟨k, hk, hk'⟩ := h.exists_growth_mark
  obtain ⟨C, hc, hΛ⟩ := h.secondMoment
  have htop := ne_top_of_le_ne_top hc (h.tsum_sq_mul_le hΛ)
  let C' := (∑' i : ℕ, (i : ℝ≥0∞) ^ 2 * ρ i).toReal
  have hp := NNReal.coe_pos.mpr (pos_of_ne_zero hk')
  let K := 2 * (C' + 2 / R) / ρ k
  have hK : 0 ≤ K := by unfold K C'; positivity
  have hcoeff : C' + 2 / R ≤ K / 2 * ρ k := by
    unfold K
    apply le_of_eq
    field_simp
  refine ⟨K, hK, fun a ha A hA hac t S hS ↦ ?_⟩
  let n := (A.card : ℝ)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ A.card from hA.card_pos)
  have hn' : 0 < n := by linarith
  have he : holdRate L A = n * R := holdRate_of_isActive (h.intrinsic_active hA)
  rw [he]
  let w := slope g a n t R
  let V := potential g K a n t S
  refine lintegral_jump_le (h.intrinsic_active hA) htop (V - w * g / R + 2 / (n * R) ^ 2)
    w (1 / n ^ 2) (K / (2 * n ^ 2)) k
    (drift_algebra hn' hR h.growthRate_pos hcoeff V w) ?_
  intro j hj
  have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (fun e ↦ hj (e.symm ▸ h.deathRate_eq_zero))
  have hd : 0 ≤ (j : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hj')
  have hN := add_pos_of_pos_of_nonneg hn' hd
  have hu := clockMean_le (t := t) (S := S) (a := a) h.growthRate_pos hR hn hK hj' hk
  obtain ⟨hl, hi⟩ := lintegral_potential (t := t) h.growthRate_pos (mul_pos hn' hR) hN ha hK hS
  refine ⟨hl.trans hu, ?_⟩
  conv_rhs => rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun u hu' ↦ ?_
  have hcard : ((replace A u j).card : ℝ) = n + (j - 1 : ℝ) := by
    rw [card_replace hac hu', Nat.cast_add, Nat.cast_sub hA.card_pos, Nat.cast_one]
    unfold n
    ring
  simp only [hcard]
  exact hi.trans_le (ENNReal.ofReal_le_ofReal hu)

/-- Under `IsGeneralizedLogistic Λ ρ T`, the intrinsic chain from one ancestor is nonempty
at every jump almost surely under `stepLaw (fun _ ↦ ρ)`. -/
lemma ae_nonempty_intrinsic :
    ∀ᵐ ω ∂stepLaw (fun _ ↦ ρ), ∀ i, (ctmcJumpChain {[]} ω i).Nonempty := by
  filter_upwards [JumpHold.ae_step_mem_support (jumpPMF fun _ ↦ ρ)] with ω hω
  intro i
  induction i with
  | zero => exact Finset.singleton_nonempty _
  | succ i ih =>
    rw [ctmcJumpChain]
    rcases eq_or_replace_of_mem_support (hω i (ctmcJumpChain {[]} ω i)) with e | ⟨u, _, j, hj, e⟩
    · rwa [e]
    rw [← e]
    have hj' : j ≠ 0 := fun e ↦ hj (e.symm ▸ h.deathRate_eq_zero)
    exact ⟨u ++ [0], Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hj'), rfl⟩))⟩

private noncomputable def clockState (ρ : ℕ → ℝ≥0) (n : ℕ) (ω : Steps) :
    Finset (List ℕ) × ℝ × ℝ :=
  let q := holdRate (fun _ ↦ ρ)
  (ctmcJumpChain {[]} ω n, JumpHold.jumpTime q {[]} ω n,
    ∑ i ∈ Finset.range n, JumpHold.holdingTime q {[]} ω i ^ 2)

omit h in
private lemma measurable_clockState (ρ : ℕ → ℝ≥0) (n : ℕ) :
    Measurable[stepPast n] (clockState ρ n) := by
  refine (measurable_chain {[]} n).prodMk ((measurable_jumpTime _ {[]} n).prodMk
    (Finset.measurable_fun_sum _ fun i hi ↦ ?_))
  have h := Finset.mem_range.mp hi
  have hY := (measurable_chain {[]} i).mono (stepPast.mono h.le) le_rfl
  exact ((measurable_coord_observationFiltration h).snd.div
    ((measurable_of_countable (holdRate fun _ ↦ ρ)).comp hY)).pow_const 2

private noncomputable def clockValue (g K a : ℝ) (p : Finset (List ℕ) × ℝ × ℝ) :=
  ENNReal.ofReal (potential g K a p.1.card p.2.1 p.2.2)

omit h in
private lemma measurable_clockValue (g K a : ℝ) : Measurable (clockValue g K a) := by
  refine measurable_from_prod_countable_right fun A ↦ ?_
  unfold clockValue potential
  dsimp only
  fun_prop

private lemma potentials_converge :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, 1 ≤ a → ∀ᵐ ω ∂stepLaw (fun _ ↦ ρ), ∃ c : ℝ,
      Tendsto (fun i ↦ (clockValue (growthRate ρ) K a (clockState ρ i ω)).toReal)
        atTop (𝓝 c) := by
  obtain ⟨K, hK, hd⟩ := h.intrinsic_drift
  refine ⟨K, hK, fun a ha ↦ ?_⟩
  let L := fun _ : ℕ ↦ ρ
  let q := holdRate L
  let V := clockValue (growthRate ρ) K a
  have hv := measurable_clockValue (growthRate ρ) K a
  apply ae_tendsto_potential (V := fun n ω ↦ V (clockState ρ n ω))
  · exact fun i ↦ hv.comp (measurable_clockState ρ i)
  · simp [clockState, JumpHold.jumpTime, V, clockValue, ctmcJumpChain]
  intro i s hs
  let F := fun (p : Finset (List ℕ) × ℝ × ℝ) (B : Finset (List ℕ)) (e : ℝ) ↦
    V (B, p.2.1 + e / q p.1, p.2.2 + (e / q p.1) ^ 2)
  have hf : Measurable (fun p : (Finset (List ℕ) × ℝ × ℝ) × Finset (List ℕ) × ℝ ↦
      F p.1 p.2.1 p.2.2) := by
    have hw : Measurable (fun p : (Finset (List ℕ) × ℝ × ℝ) × Finset (List ℕ) × ℝ ↦
        p.2.2 / q p.1.1) := measurable_snd.snd.div
      ((measurable_of_countable q).comp measurable_fst.fst)
    exact hv.comp (measurable_snd.fst.prodMk ((measurable_fst.snd.fst.add hw).prodMk
      (measurable_fst.snd.snd.add (hw.pow_const 2))))
  have he (ω : Steps) : V (clockState ρ (i + 1) ω) =
      F (clockState ρ i ω) ((ω i).1 (ctmcJumpChain {[]} ω i)) (ω i).2 := by
    simp only [V, F, clockState, ctmcJumpChain, JumpHold.jumpTime, Finset.sum_range_succ]
    rfl
  simp_rw [he]
  refine le_trans (setLIntegral_next L (measurable_clockState ρ i) hs measurable_fst hf).le ?_
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae h.ae_nonempty_intrinsic,
    ae_restrict_of_ae (ae_unique_ancestor L)] with ω hne hanc
  have hac : IsAntichain (@List.IsPrefix ℕ) ↑(ctmcJumpChain {[]} ω i) := by
    intro u hu v hv hne hp
    obtain ⟨w, _, hw⟩ := hanc i i le_rfl v hv
    exact hne ((hw u ⟨hu, hp⟩).trans (hw v ⟨hv, List.prefix_refl v⟩).symm)
  exact hd a ha _ (hne i) hac _ _ (by
    simp only [clockState]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Assume `IsGeneralizedLogistic Λ ρ T` and start from a single ancestor. Almost surely under
the intrinsic step law `stepLaw (fun _ ↦ ρ)`, the population size at successive jump times `t`,
multiplied by `exp (-(growthRate ρ * t))`, converges to a strictly positive finite limit
and the holding times tend to zero. -/
theorem ae_intrinsic_jumps :
    let L := fun _ : ℕ ↦ ρ
    let q := holdRate L
    ∀ᵐ ω ∂stepLaw L, (∃ W : ℝ, 0 < W ∧ Tendsto (fun i ↦
      Real.exp (-(growthRate ρ * JumpHold.jumpTime q {[]} ω i)) * (ctmcJumpChain {[]} ω i).card)
      atTop (𝓝 W)) ∧ Tendsto (JumpHold.holdingTime q {[]} ω) atTop (𝓝 0) := by
  intro L q
  obtain ⟨K, hK, hv⟩ := h.potentials_converge
  filter_upwards [h.ae_nonempty_intrinsic, hv 1 le_rfl, hv 2 (by norm_num)] with ω hn h₁ h₂
  obtain ⟨c₁, h₁⟩ := h₁
  obtain ⟨c₂, h₂⟩ := h₂
  let g := growthRate ρ
  let N := fun i ↦ ((ctmcJumpChain {[]} ω i).card : ℝ)
  let t := JumpHold.jumpTime q {[]} ω
  let S := fun i ↦ ∑ j ∈ Finset.range i, JumpHold.holdingTime q {[]} ω j ^ 2
  have hp (i) : 0 < N i := Nat.cast_pos.mpr (hn i).card_pos
  have hs (i) : 0 ≤ S i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he (a : ℝ) (ha : 1 ≤ a) (i) : (clockValue (growthRate ρ) K a (clockState ρ i ω)).toReal =
      potential g K a (N i) (t i) (S i) :=
    ENNReal.toReal_ofReal ((hs i).trans (potential_ge ha hK (hp i)))
  simp_rw [he 1 le_rfl] at h₁
  simp_rw [he 2 (by norm_num)] at h₂
  obtain ⟨M, hM⟩ := h₁.bddAbove_range
  have hb (i) : potential g K 1 (N i) (t i) (S i) ≤ M := hM (Set.mem_range_self i)
  constructor
  · have hw : Tendsto (fun i ↦ Real.exp (-(g * t i)) * N i) atTop (𝓝 (c₂ - c₁)) := by
      refine (h₂.sub h₁).congr' (Eventually.of_forall fun i ↦ ?_)
      unfold potential
      ring
    refine ⟨c₂ - c₁, (Real.exp_pos (-M)).trans_le (ge_of_tendsto' hw fun i ↦ ?_), hw⟩
    rw [← Real.exp_log (hp i), ← Real.exp_add, Real.exp_le_exp]
    have hm := hb i
    unfold potential at hm
    linarith [hs i, div_nonneg hK (hp i).le, mul_pos (Real.exp_pos (-(g * t i))) (hp i)]
  · have hsum : Summable (fun j ↦ JumpHold.holdingTime q {[]} ω j ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
        (fun i ↦ (potential_ge le_rfl hK (hp i)).trans (hb i))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsum.tendsto_atTop_zero

/-- Under `IsGeneralizedLogistic Λ ρ T`, the sizes at successive jumps from one ancestor
tend to infinity almost surely under the intrinsic step law `stepLaw (fun _ ↦ ρ)`. -/
lemma ae_tendsto_intrinsic_card :
    ∀ᵐ ω ∂stepLaw (fun _ ↦ ρ), Tendsto (fun i ↦ (ctmcJumpChain {[]} ω i).card) atTop atTop := by
  filter_upwards [h.ae_intrinsic_jumps, h.intrinsic_nonexplosion {[]}] with ω hw ht
  obtain ⟨⟨W, hW, hlim⟩, _⟩ := hw
  have hd := Real.tendsto_exp_atTop.comp (ht.const_mul_atTop h.growthRate_pos)
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (hd.atTop_mul_pos hW hlim).congr' (Eventually.of_forall fun i ↦ ?_)
  simp [← mul_assoc, ← Real.exp_add]

/-- Assume `IsGeneralizedLogistic Λ ρ T`. Almost surely under `stepLaw (fun _ ↦ ρ)`,
`martingaleLimit ρ ω` is positive and the intrinsic size from one ancestor, scaled by
`exp (-(growthRate ρ * t))`, tends to this limit as time `t` tends to infinity. -/
theorem ae_tendsto_martingaleLimit :
    ∀ᵐ ω ∂stepLaw (fun _ ↦ ρ), 0 < martingaleLimit ρ ω ∧
      Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(growthRate ρ * t)) * size (fun _ ↦ ρ) ω t)
        atTop (𝓝 (martingaleLimit ρ ω)) := by
  let L := fun _ : ℕ ↦ ρ
  let q := holdRate L
  let g := growthRate ρ
  filter_upwards [h.ae_intrinsic_jumps, h.intrinsic_nonexplosion {[]},
    PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L),
    ae_strictMono_jumpTime L {[]}] with ω hw ht hp hm
  obtain ⟨⟨W, hW, hlim⟩, hwait⟩ := hw
  let σ := JumpHold.jumpTime q {[]} ω
  have hcut (t : ℝ≥0) : ∃ i, σ i ≤ t ∧ (t : ℝ) < σ (i + 1) := by
    obtain ⟨i, _, hi⟩ := ht.exists_le_lt_succ (a := 0) (x := (t : ℝ))
      (by simp [JumpHold.jumpTime])
    exact ⟨i, hi⟩
  choose i hi hj using hcut
  have htime : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr
    tendsto_id
  have hi' : Tendsto i atTop atTop := by
    refine Filter.tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [htime.eventually_ge_atTop (σ n)] with t ht
    by_contra! he
    exact (hj t).not_ge ((hm.monotone (Nat.succ_le_of_lt he)).trans ht)
  have he : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) - σ (i t)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hwait.comp hi')
      (fun t ↦ sub_nonneg.mpr (hi t)) (fun t ↦ ?_)
    have hh : σ (i t + 1) = σ (i t) + JumpHold.holdingTime q {[]} ω (i t) :=
      Finset.sum_range_succ _ _
    exact (sub_lt_iff_lt_add'.mpr ((hj t).trans_eq hh)).le
  have hm' : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(g * t)) * size L ω t) atTop (𝓝 W) := by
    have hu := Real.continuous_exp.continuousAt.tendsto.comp (he.const_mul g).neg
    simp only [mul_zero, neg_zero, Real.exp_zero] at hu
    have hv := hu.mul (hlim.comp hi')
    rw [one_mul] at hv
    refine hv.congr' (Eventually.of_forall fun t ↦ ?_)
    have hy : size L ω t = (ctmcJumpChain {[]} ω (i t)).card :=
      congrArg Finset.card (JumpHold.path_eq_ctmcJumpChain (holdRate_pos L)
        (fun k ↦ (hp k).le) (hi t) (hj t))
    simp only [Function.comp_apply, hy, ← mul_assoc, ← Real.exp_add]
    change Real.exp (-(g * (t - σ (i t))) + -(g * σ (i t))) * _ = _
    ring_nf
  have hw' : martingaleLimit ρ ω = W := hm'.limUnder_eq
  rw [hw']
  exact ⟨hW, hm'⟩

/-- Under `IsGeneralizedLogistic Λ ρ T`, the martingale limit is almost everywhere
measurable for the intrinsic step law `stepLaw (fun _ ↦ ρ)`. -/
lemma aemeasurable_martingaleLimit :
    AEMeasurable (martingaleLimit ρ) (stepLaw fun _ ↦ ρ) := by
  refine aemeasurable_of_tendsto_metrizable_ae (f := fun t : ℝ≥0 ↦ fun ω ↦
    Real.exp (-(growthRate ρ * t)) * (size (fun _ ↦ ρ) ω t : ℝ)) atTop ?_
    (h.ae_tendsto_martingaleLimit.mono fun _ hw ↦ hw.2)
  intro t
  have hm := measurable_population (fun _ ↦ ρ) (measurable_const (a := t))
  exact (measurable_const.mul ((measurable_of_countable
    (fun A : Finset (List ℕ) ↦ (A.card : ℝ))).comp hm)).aemeasurable

end IsGeneralizedLogistic

/-! ## Drift of descendant frequencies -/

open Finset

/-- Fraction of the population `A` descended from the label `v`, including `v` itself. -/
@[expose] noncomputable def frequency (v : List ℕ) (A : Finset (List ℕ)) : ℝ :=
  ((A.filter (v <+: ·)).card : ℝ) / A.card

/-- The descendant frequency lies in `[0, 1]`, including for an empty population. -/
lemma frequency_mem (v : List ℕ) (A : Finset (List ℕ)) : frequency v A ∈ Set.Icc (0 : ℝ) 1 := by
  unfold frequency
  refine ⟨by positivity, ?_⟩
  by_cases hA : A.card = 0
  · simp [hA]
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

variable {v u : List ℕ}

private lemma frequency_replace (hac : IsAntichain (@List.IsPrefix ℕ) ↑A)
    (hprev : ∀ x ∈ A, x <+: v → x = v) (hu : u ∈ A) (j : ℕ) :
    frequency v (replace A u j) =
      (((A.filter (v <+: ·)).card : ℝ) + (j - 1 : ℝ) * (if v <+: u then 1 else 0)) /
        ((A.card : ℝ) + (j - 1 : ℝ)) := by
  have hn : 0 < A.card := card_pos.mpr ⟨u, hu⟩
  have hd : ((replace A u j).card : ℝ) = (A.card : ℝ) + (j - 1 : ℝ) := by
    rw [card_replace hac hu, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
    ring
  unfold frequency
  rw [hd, replace, filter_union, filter_erase]
  by_cases h : v <+: u
  · have he : (children u j).filter (v <+: ·) = children u j := by
      refine filter_true_of_mem fun x hx ↦ ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact h.trans (List.prefix_append _ _)
    have hm : u ∈ A.filter (v <+: ·) := mem_filter.mpr ⟨hu, h⟩
    have hdis : Disjoint ((A.filter (v <+: ·)).erase u) (children u j) := by
      refine disjoint_left.mpr fun x hx ↦ disjoint_left.mp (disjoint_erase_children hac hu j) ?_
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_filter.mp (mem_erase.mp hx).2).1⟩
    rw [he, card_union_of_disjoint hdis, card_children, card_erase_of_mem hm,
      Nat.cast_add, Nat.cast_sub (card_pos.mpr ⟨u, hm⟩), Nat.cast_one, ite_eq_left h]
    ring
  · have he : (children u j).filter (v <+: ·) = ∅ := by
      refine filter_false_of_mem fun x hx hp ↦ ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append u [i]) with h' | h'
      · exact h h'
      exact h ((hprev u hu h') ▸ List.prefix_refl _)
    rw [he, union_empty, erase_eq_of_notMem (by simp [h]), ite_eq_right h, mul_zero, add_zero]

private lemma frequency_change (hac : IsAntichain (@List.IsPrefix ℕ) ↑A)
    (hprev : ∀ x ∈ A, x <+: v → x = v) (hn : 2 ≤ (A.card : ℝ)) (hu : u ∈ A) (j : ℕ) :
    frequency v (replace A u j) - frequency v A =
      (j - 1 : ℝ) / (A.card + (j - 1 : ℝ)) *
        ((if v <+: u then (1 : ℝ) else 0) - frequency v A) := by
  have hp : 0 < (A.card : ℝ) := by linarith
  have h' : 0 < (A.card : ℝ) + (j - 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [frequency_replace hac hprev hu]
  unfold frequency
  field_simp
  ring

private lemma frequency_change_sum (hac : IsAntichain (@List.IsPrefix ℕ) ↑A)
    (hprev : ∀ x ∈ A, x <+: v → x = v) (hn : 2 ≤ (A.card : ℝ)) (j : ℕ) :
    ∑ u ∈ A, (frequency v (replace A u j) - frequency v A) = 0 := by
  have hp : 0 < (A.card : ℝ) := by linarith
  rw [sum_congr rfl (fun u hu ↦ frequency_change hac hprev hn hu j), ← mul_sum,
    sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, frequency, mul_div_cancel₀ _ hp.ne',
    sub_self, mul_zero]

private lemma frequency_change_sq (hac : IsAntichain (@List.IsPrefix ℕ) ↑A)
    (hprev : ∀ x ∈ A, x <+: v → x = v) (hn : 2 ≤ (A.card : ℝ)) (hu : u ∈ A) (j : ℕ) :
    (frequency v (replace A u j) - frequency v A) ^ 2 ≤
      4 / (A.card : ℝ) ^ 2 * (j - 1 : ℝ) ^ 2 := by
  have hp : 0 < (A.card : ℝ) := by linarith
  have h' : (A.card : ℝ) / 2 ≤ A.card + (j - 1 : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsq : ((if v <+: u then (1 : ℝ) else 0) - frequency v A) ^ 2 ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := frequency_mem v A
    split <;> nlinarith
  rw [frequency_change hac hprev hn hu j, mul_pow, div_pow]
  calc
    _ ≤ (j - 1 : ℝ) ^ 2 / ((A.card : ℝ) / 2) ^ 2 * 1 := by gcongr
    _ = _ := by ring

private lemma power_step {n D s : ℝ} (hn : 2 ≤ n) (hd : -1 ≤ D) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (n + D) ^ (-s) ≤ n ^ (-s) + (-(n ^ (-s)) * s / n) * D +
      (2 * n ^ (-s) * s / n ^ 2) * D ^ 2 := by
  have hp : 0 < n := by linarith
  have hx : 0 < n + D := by linarith
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ n / (n + D) - 1 by linarith [div_pos hp hx]) hs.1.le hs.2.le
  rw [show 1 + (n / (n + D) - 1) = n / (n + D) by ring,
    Real.div_rpow hp.le hx.le, div_eq_mul_inv, ← Real.rpow_neg hx.le] at h
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hp (-s)).le
  rw [← mul_assoc, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  refine hmul.trans ?_
  have ht : 1 + s * (n / (n + D) - 1) ≤ 1 - s * D / n + 2 * s * D ^ 2 / n ^ 2 := by
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hs.1.le (sq_nonneg D)) (show 0 ≤ n + 2 * D by linarith)]
  convert mul_le_mul_of_nonneg_left ht (Real.rpow_pos_of_pos hp (-s)).le using 1
  ring

/-- The size raised to `-s` plus `a` times the squared difference between the descendant
frequency of `v` and the reference frequency `f`. -/
@[expose] noncomputable def frequencyPotential (s a f : ℝ) (v : List ℕ) (A : Finset (List ℕ)) : ℝ :=
  (A.card : ℝ) ^ (-s) + a * (frequency v A - f) ^ 2

/-- For `a ≥ 0`, the frequency potential is nonnegative for all exponents,
reference frequencies, labels, and populations. -/
lemma frequencyPotential_nonneg {a : ℝ} (ha : 0 ≤ a) (s f : ℝ) (v : List ℕ)
    (A : Finset (List ℕ)) : 0 ≤ frequencyPotential s a f v A := by
  unfold frequencyPotential
  positivity

private lemma frequency_majorant {s a : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 ≤ a)
    (hac : IsAntichain (@List.IsPrefix ℕ) ↑A) (hprev : ∀ x ∈ A, x <+: v → x = v)
    (hn : 2 ≤ (A.card : ℝ)) (f : ℝ) (j : ℕ) :
    let n := (A.card : ℝ)
    let D := (j : ℝ) - 1
    ∑ u ∈ A, frequencyPotential s a f v (replace A u j) ≤
      n * (frequencyPotential s a f v A + (-(n ^ (-s)) * s / n) * D +
        (2 * n ^ (-s) * s / n ^ 2 + a * (4 / n ^ 2)) * D ^ 2) := by
  intro n D
  let b := frequencyPotential s a f v A + (-(n ^ (-s)) * s / n) * D +
    (2 * n ^ (-s) * s / n ^ 2 + a * (4 / n ^ 2)) * D ^ 2
  let Δ := fun u ↦ frequency v (replace A u j) - frequency v A
  have hD : -1 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ ∑ u ∈ A, (b + (2 * a * (frequency v A - f)) * Δ u) := by
      refine sum_le_sum fun u hu ↦ ?_
      have he : ((replace A u j).card : ℝ) = n + D := by
        rw [card_replace hac hu, Nat.cast_add, Nat.cast_sub (card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
        unfold n D
        ring
      rw [frequencyPotential, he]
      have hsq : (Δ u) ^ 2 ≤ 4 / n ^ 2 * D ^ 2 := frequency_change_sq hac hprev hn hu j
      have hq : frequency v (replace A u j) - f = frequency v A - f + Δ u := by
        unfold Δ
        ring
      rw [hq]
      have hp := power_step hn hD hs
      change (n + D) ^ (-s) ≤ n ^ (-s) + _ * D + _ * D ^ 2 at hp
      unfold b frequencyPotential n at *
      linarith only [hp, mul_le_mul_of_nonneg_left hsq ha]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, show ∑ u ∈ A, Δ u = 0 from
        frequency_change_sum hac hprev hn j, mul_zero, add_zero, sum_const, nsmul_eq_mul]

private lemma frequency_drift_algebra {n s a c C R g M : ℝ} (hn : 0 < n) (hs : 0 < s)
    (ha : 0 ≤ a) (hg : c / n ^ (1 - s) ≤ g) (hC : M ≤ C)
    (hl : 2 * n ^ (-s) * s * C + 4 * a * C ≤ s * c) (V : ℝ) :
    V * R + (-(n ^ (-s)) * s / n) * g +
      (2 * n ^ (-s) * s / n ^ 2 + a * (4 / n ^ 2)) * M ≤ R * V := by
  have hp : 0 < n ^ (-s) := Real.rpow_pos_of_pos hn _
  have he : n ^ (1 - s) = n * n ^ (-s) := by rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one]
  rw [he] at hg
  have h₁ := (div_le_iff₀ (mul_pos hn hp)).mp hg
  have h₂ : (2 * n ^ (-s) * s + 4 * a) * M ≤ (2 * n ^ (-s) * s + 4 * a) * C :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  field_simp
  linarith only [h₂, hl, mul_le_mul_of_nonneg_left h₁ hs.le]

/-- Let `A` be a prefix antichain of size `n ≥ 2` containing no strict prefix of `v`.
Suppose `0 < s < 1`, `a ≥ 0`, `c > 0`, and `C ≥ 0`. At size `n`, assume the second moment
of the offspring rates is at most `C` and the growth rate is at least `c / n^(1-s)`.
If `2 n^(-s) s C + 4 a C ≤ s c`, the expected frequency potential after one jump is at most
its current value for any reference frequency `f`. -/
theorem lintegral_frequencyPotential_le {s a c C : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hc : 0 < c) (hac : IsAntichain (@List.IsPrefix ℕ) ↑A)
    (hprev : ∀ x ∈ A, x <+: v → x = v) (hn : 2 ≤ (A.card : ℝ))
    (hC : ∑' i : ℕ, (i : ℝ≥0∞) ^ 2 * L A.card i ≤ ENNReal.ofReal C)
    (hC' : 0 ≤ C) (hg : c / (A.card : ℝ) ^ (1 - s) ≤ growthRate (L A.card))
    (hl : 2 * (A.card : ℝ) ^ (-s) * s * C + 4 * a * C ≤ s * c) (f : ℝ) :
    ∫⁻ B, ENNReal.ofReal (frequencyPotential s a f v B) ∂(jumpPMF L A).toMeasure ≤
      ENNReal.ofReal (frequencyPotential s a f v A) := by
  let n := (A.card : ℝ)
  have hn' : 0 < (A.card : ℝ) := by linarith
  have hg' := lt_of_lt_of_le (div_pos hc (Real.rpow_pos_of_pos hn' _)) hg
  have htop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC
  have hact : IsActive L A := ⟨card_pos.mp (Nat.cast_pos.mp hn'), eventRate_ne_zero hg',
    eventRate_ne_top (firstMoment_ne_top htop)⟩
  refine lintegral_jump_le hact htop (frequencyPotential s a f v A) (-(n ^ (-s)) * s / n)
    (2 * n ^ (-s) * s / n ^ 2 + a * (4 / n ^ 2)) 0 0 ?_ ?_
  · rw [zero_mul, sub_zero]
    refine frequency_drift_algebra hn' hs.1 ha hg ?_ hl _
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hC
    rw [ENNReal.toReal_ofReal hC'] at hm
    linarith [ENNReal.toReal_nonneg (a := eventRate (L A.card))]
  · intro j _
    simp only [ite_self, sub_zero]
    have hu := frequency_majorant hs ha hac hprev hn f j
    have hnn (u) (_ : u ∈ A) := frequencyPotential_nonneg ha s f v (replace A u j)
    constructor
    · exact nonneg_of_mul_nonneg_right ((sum_nonneg hnn).trans hu) hn'
    · rw [← ENNReal.ofReal_sum_of_nonneg hnn]
      simpa only [ENNReal.ofReal_mul hn'.le, ENNReal.ofReal_natCast] using
        ENNReal.ofReal_le_ofReal hu

/-! ## Uniform control after a large population is reached -/

open IteratedRandomMap

private lemma measure_crossing (L : ℕ → ℕ → ℝ≥0) (A : Finset (List ℕ))
    (P : Finset (List ℕ) → Prop) (V : Finset (List ℕ) → ℝ≥0∞) {d : ℝ≥0∞}
    (hd : d ≠ 0) (hd' : d ≠ ∞)
    (hV : ∀ B, P B → V B < d → ∫⁻ C, V C ∂(jumpPMF L B).toMeasure ≤ V B) :
    stepLaw L {ω | ∃ j, (∀ i < j, P (ctmcJumpChain A ω i)) ∧ d ≤ V (ctmcJumpChain A ω j)} ≤
      V A / d := by
  classical
  let f := fun (B : Finset (List ℕ)) (p : Step) ↦ if P B then p.1 B else B
  have hm : Measurable (fun p : Finset (List ℕ) × Step ↦ f p.1 p.2) := by
    refine measurable_from_prod_countable_right fun B ↦ ?_
    by_cases h : P B
    · simp only [f, h, ↓reduceIte]
      exact (measurable_pi_apply B).comp measurable_fst
    · simp [f, h, measurable_const]
  let ν := JumpHold.stepMeasure (jumpPMF L)
  have hs (B) (h : V B < d) : ∫⁻ p, V (f B p) ∂ν ≤ V B + 0 := by
    by_cases hp : P B
    · have he : ν.map (fun p ↦ p.1 B) = (jumpPMF L B).toMeasure := by
        have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
        change ν.map ((fun x ↦ x B) ∘ Prod.fst) = _
        rw [← Measure.map_map (measurable_pi_apply B) measurable_fst]
        unfold ν JumpHold.stepMeasure
        rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
      simp only [f, hp, ↓reduceIte, add_zero]
      rw [← lintegral_map (measurable_of_countable V) ((measurable_pi_apply B).comp measurable_fst),
        he]
      exact hV B hp h
    · simp [f, hp, ν]
  have hmono : Monotone (breachSet f V d A) := by
    rintro n m h ω ⟨i, hi, h'⟩
    exact ⟨i, hi.trans h, h'⟩
  refine le_trans (measure_mono (t := ⋃ j, breachSet f V d A j) ?_) ?_
  · rintro ω ⟨j, hj, h'⟩
    have he (i : ℕ) (hi : i ≤ j) : run f A ω i = ctmcJumpChain A ω i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [run_succ, ih (by omega)]
        simp [f, hj i hi, ctmcJumpChain]
    exact Set.mem_iUnion.mpr ⟨j, j, le_rfl, (he j le_rfl).symm ▸ h'⟩
  rw [hmono.measure_iUnion]
  refine iSup_le fun j ↦ ?_
  change pathMeasure ν (breachSet f V d A j) ≤ V A / d
  simpa only [mul_zero, add_zero] using
    meas_breachSet_le_div ν hm (measurable_of_countable V) hd hd' hs A j

/-- Starting from `A`, the size drops below `m` or the frequency of `v` changes by at least
`ε` at a jump, while the size predicate `P` holds through that jump and no living label has
been a strict prefix of `v`. The antichain test is included for arbitrary driving sequences. -/
@[expose] def frequencyExit (P : ℕ → Prop) (m : ℕ) (ε : ℝ) (v : List ℕ)
    (A : Finset (List ℕ)) : Set Steps :=
  {ω | ∃ j, (∀ i ≤ j, let B := ctmcJumpChain A ω i
    P B.card ∧ IsAntichain (@List.IsPrefix ℕ) ↑B ∧ ∀ x ∈ B, x <+: v → x = v) ∧
    ((ctmcJumpChain A ω j).card < m ∨ ε ≤ |frequency v (ctmcJumpChain A ω j) - frequency v A|)}

/-- The exit event is measurable for any size predicate, size and frequency thresholds,
label, and starting population. -/
lemma measurableSet_frequencyExit (P : ℕ → Prop) (m : ℕ) (ε : ℝ) (v : List ℕ)
    (A : Finset (List ℕ)) : MeasurableSet (frequencyExit P m ε v A) := by
  have hm (i) (Q : Finset (List ℕ) → Prop) : MeasurableSet {ω | Q (ctmcJumpChain A ω i)} :=
    ((measurable_chain A i).mono (stepPast.le i) le_rfl) (t := {B | Q B}) MeasurableSet.of_discrete
  rw [frequencyExit, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun j ↦ ?_
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun i ↦ ?_).inter (hm j fun B ↦
    B.card < m ∨ ε ≤ |frequency v B - frequency v A|)
  exact hm i fun B ↦ i ≤ j → P B.card ∧ IsAntichain (@List.IsPrefix ℕ) ↑B ∧
    ∀ x ∈ B, x <+: v → x = v

/-- For `0 < s < 1`, positive `c`, `C`, and `ε`, and any size threshold `m`, there exists
`d > 0` such that for all rates `L` and predicates `P` satisfying the following bounds,
`stepLaw L` assigns `frequencyExit P m ε v A` probability at most `A.card ^ (-s) / d` for
every label `v` and starting population `A`. Each size `n` satisfying `P` must be nonzero
with growth rate at least `c / n^(1-s)`, and at every nonzero size the second moment of
the offspring rates must be at most `C`. -/
theorem frequencyExit_bound {s c C : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    (hC : 0 < C) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (L : ℕ → ℕ → ℝ≥0) (P : ℕ → Prop),
      (∀ n, P n → n ≠ 0 ∧ c / (n : ℝ) ^ (1 - s) ≤ growthRate (L n)) →
      (∀ n, n ≠ 0 → ∑' i : ℕ, (i : ℝ≥0∞) ^ 2 * L n i ≤ ENNReal.ofReal C) →
      ∀ v A, stepLaw L (frequencyExit P m ε v A) ≤
        ENNReal.ofReal ((A.card : ℝ) ^ (-s)) / ENNReal.ofReal d := by
  let a := s * c / (8 * C)
  have hs' := hs.1
  have ha : 0 < a := by unfold a; positivity
  let M := max (m : ℝ) 2
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let d := min (M ^ (-s)) (min (a * ε ^ 2) (c / (4 * C)))
  have hd : 0 < d := lt_min (Real.rpow_pos_of_pos hM _) (lt_min (by positivity) (by positivity))
  refine ⟨d, hd, fun L P hg hb v A ↦ ?_⟩
  let V := fun B ↦ ENNReal.ofReal (frequencyPotential s a (frequency v A) v B)
  let Q := fun B : Finset (List ℕ) ↦ P B.card ∧ IsAntichain (@List.IsPrefix ℕ) ↑B ∧
    ∀ x ∈ B, x <+: v → x = v
  have hsmall (B : Finset (List ℕ)) (hB : P B.card) (hm : (B.card : ℝ) ≤ M) :
      ENNReal.ofReal d ≤ V B := by
    have hp : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hg _ hB).1)
    exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
      ((Real.rpow_le_rpow_of_nonpos hp hm (neg_nonpos.mpr hs.1.le)).trans
        (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _)))))
  have hbound (B) (hq : Q B) (h : V B < ENNReal.ofReal d) :
      ∫⁻ D, V D ∂(jumpPMF L B).toMeasure ≤ V B := by
    have hn := lt_of_not_ge (fun he ↦ h.not_ge (hsmall B hq.1 he))
    have hx : (B.card : ℝ) ^ (-s) ≤ c / (4 * C) := by
      refine le_trans (b := d) ?_ ((min_le_right _ _).trans (min_le_right _ _))
      have hh := (ENNReal.ofReal_le_ofReal_iff hd.le).mp h.le
      exact (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans hh
    refine lintegral_frequencyPotential_le hs ha.le hc hq.2.1 hq.2.2
      ((le_max_right _ _).trans hn.le) (hb _ (hg _ hq.1).1) hC.le (hg _ hq.1).2 ?_ _
    have h₁ := (le_div_iff₀ (by positivity : 0 < 4 * C)).mp hx
    have h₂ : 4 * a * C = s * c / 2 := by unfold a; field_simp; norm_num
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hs.1.le]
  have hv : V A = ENNReal.ofReal ((A.card : ℝ) ^ (-s)) := by simp [V, frequencyPotential]
  rw [← hv]
  refine le_trans (measure_mono ?_) (measure_crossing L A Q V
    (ENNReal.ofReal_ne_zero_iff.mpr hd) ENNReal.ofReal_ne_top hbound)
  rintro ω ⟨j, hj, he⟩
  refine ⟨j, fun i hi ↦ hj i hi.le, ?_⟩
  rcases he with hsize | hfreq
  · exact hsmall _ (hj j le_rfl).1 ((Nat.cast_le.mpr hsize.le).trans (le_max_left _ _))
  · have hsq := sq_le_sq.mpr ((abs_of_pos hε).trans_le hfreq)
    refine ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ((min_le_left _ _).trans ?_))
    unfold frequencyPotential
    exact (mul_le_mul_of_nonneg_left hsq ha.le).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-! ## Restart at a deterministic jump index -/

/-- For a `stepPast n`-measurable observation `X`, the joint law of `X` and the steps
starting at index `n` under `stepLaw L` is the product of the law of `X` and `stepLaw L`. -/
lemma map_past_shift (L : ℕ → ℕ → ℝ≥0) (hX : Measurable[stepPast n] X) :
    (stepLaw L).map (fun ω ↦ (X ω, ctmcShift n ω)) =
      ((stepLaw L).map X).prod (stepLaw L) := by
  have hsh : Measurable (ctmcShift (ι := Finset (List ℕ)) n) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)
  have hi : IndepFun X (ctmcShift n) (stepLaw L) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (ctmc_indep_infinitePi (JumpHold.stepMeasure (jumpPMF L)) n) (hX.comap_le.trans ?_))
      (measurable_ctmcShift n).comap_le
    change MeasurableSpace.comap ((range n).restrict : Steps → _) MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂ (f := fun j (_ : j ∈ Set.Iio n) ↦
      MeasurableSpace.comap (fun ω : Steps ↦ ω j) inferInstance) k (mem_range.mp k.2)
  rw [hi.map_prod_eq_prod_map_map (hX.mono (stepPast.le n) le_rfl).aemeasurable hsh.aemeasurable,
    stepLaw, JumpHold.inputMeasure, ctmc_map_shift_infinitePi]

/-- Let `X` be a `stepPast n`-measurable observation in a countable measurable space
with measurable singletons. For measurable events `E x`, the probability under `stepLaw L`
that the shifted steps starting at `n` belong to `E (X ω)` equals the mean of their section
probabilities `stepLaw L (E (X ω))`. -/
lemma measure_shift_sections [Countable α] [MeasurableSingletonClass α]
    (L : ℕ → ℕ → ℝ≥0) (hX : Measurable[stepPast n] X) {E : α → Set Steps}
    (hE : ∀ x, MeasurableSet (E x)) :
    stepLaw L {ω | ctmcShift n ω ∈ E (X ω)} = ∫⁻ ω, stepLaw L (E (X ω)) ∂stepLaw L := by
  have hm := hX.mono (stepPast.le n) le_rfl
  have hsh : Measurable (ctmcShift (ι := Finset (List ℕ)) n) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)
  have hs : MeasurableSet {p : α × Steps | p.2 ∈ E p.1} :=
    measurableSet_setOfPred.mpr (measurable_from_prod_countable_right fun x ↦ (hE x).mem)
  change stepLaw L ((fun ω ↦ (X ω, ctmcShift n ω)) ⁻¹' {p | p.2 ∈ E p.1}) = _
  rw [← Measure.map_apply (hm.prodMk hsh) hs, map_past_shift L hX, Measure.prod_apply hs,
    lintegral_map (measurable_of_countable _) hm]
  rfl

/-- Suppose each living label in the chain from one ancestor has a unique living
prefix at each earlier or equal jump. Let `l ≤ n ≤ k`, with `v` alive at `l` and `P` holding
through jump `k`. If the path shifted to `n` avoids `frequencyExit P m ε v` from the population
at `n`, then the size at `k` is at least `m` and the frequency of `v` differs from its value
at `n` by less than `ε`. -/
lemma frequency_close_of_notMem {ω : Steps}
    (hanc : ∀ i k : ℕ, i ≤ k → ∀ v ∈ ctmcJumpChain {[]} ω k,
      ∃! u, u ∈ ctmcJumpChain {[]} ω i ∧ u <+: v)
    {l k m : ℕ} (hl : l ≤ n) (hk : n ≤ k) (hv : v ∈ ctmcJumpChain {[]} ω l)
    {P : ℕ → Prop} (hp : ∀ i ≤ k, P (ctmcJumpChain {[]} ω i).card)
    {ε : ℝ} (he : ctmcShift n ω ∉ frequencyExit P m ε v (ctmcJumpChain {[]} ω n)) :
    m ≤ (ctmcJumpChain {[]} ω k).card ∧
      |frequency v (ctmcJumpChain {[]} ω k) - frequency v (ctmcJumpChain {[]} ω n)| < ε := by
  by_contra! h
  apply he
  refine ⟨k - n, ?_, ?_⟩
  · intro i hi
    simp only [ctmcJumpChain_shift]
    refine ⟨hp _ (by omega), ?_, ?_⟩
    · intro x hx y hy hne hxy
      exact hne ((hanc _ _ le_rfl y hy).unique ⟨hx, hxy⟩ ⟨hy, List.prefix_refl y⟩)
    · intro x hx hxv
      obtain ⟨u, ⟨hu, hu'⟩, _⟩ := hanc l (n + i) (by omega) x hx
      have heq := (hanc l l le_rfl v hv).unique ⟨hu, hu'.trans hxv⟩ ⟨hv, List.prefix_refl v⟩
      subst u
      exact hxv.eq_of_length_le hu'.length_le
  · rw [ctmcJumpChain_shift, Nat.add_sub_of_le hk]
    exact or_iff_not_imp_left.mpr fun hn ↦ h (le_of_not_gt hn)

end ProbabilityTheory.SizeDependentBranching
