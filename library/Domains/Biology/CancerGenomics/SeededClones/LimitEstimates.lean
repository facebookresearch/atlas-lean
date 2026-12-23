/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SeededClones.SamplePaths
public import Domains.Biology.CancerGenomics.SeededClones.Immigration
public import MathlibExt.Probability.Martingale.RightContinuousConvergence

/-!
# Fluctuation estimates in the three growth regimes

Suppose `f` is nonnegative and right-continuous on `[0, ∞)` with finite left limits at positive
times, and `f(t) / (t^r exp(δt)) → x` as `t → ∞`, where `r ≥ 0`, `δ > 0`, and `x > 0`.
For birth and death rates `b, d ≥ 0`, write `λ = b - d`. Let `M(t)` be the discounted population
minus the integrated discounted source. If `λ < δ`, then `M(t) / (t^r exp((δ - λ)t)) → 0`
almost surely. If `λ ≥ δ`, then `M(t)` has bounded second moments and converges almost surely
to an integrable limit with mean zero.

## References

* [M. D. Nicholson, D. Cheek and T. Antal, *Sequential mutations in exponentially growing
  populations* (Methods, Lemma 1)][nicholson2023sequential].
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.CancerGenomics.SequentialMutants.Seeded

open MathlibExt.Analysis.WeightedPrimitive MeasureTheory.RightContinuousMartingale

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal ENNReal

/-- Discounted seeded count minus the integrated discounted source. -/
def compM (f : ℝ → ℝ) (b d : ℝ≥0) (t : ℝ≥0) (w : SeedInput) :=
  disc ((b : ℝ) - d) t * seededClones f b d w t - sourceA f ((b : ℝ) - d) t

private lemma sourceA_eq {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u → 0 ≤ f u)
    (b d : ℝ≥0) (t : ℝ≥0) :
    disc ((b : ℝ) - d) t * meanZ f b d t = sourceA f ((b : ℝ) - d) t := by
  unfold meanZ sourceA
  rw [(seeded_mean t.coe_nonneg (hi _ t.coe_nonneg) (fun u hu => hp u hu.1) b d).2,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro u _
  unfold disc
  dsimp only
  rw [mul_left_comm, ← exp_add, mul_comm (f u)]
  congr 2
  ring

/-- Subtracting the source compensator gives exactly the discounted centered population process. -/
lemma comp_eq {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u → 0 ≤ f u) (b d :
    ℝ≥0) : compM f b d = centered f b d := by
  funext t w
  unfold compM centered disc
  rw [← sourceA_eq hi hp b d t, disc, mul_sub]

/-- The compensated martingale belongs to `L²`; its second moment is the discounted integral of
the raw single-clone second moment. -/
lemma comp_square {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u → 0 ≤ f u) (b d :
    ℝ≥0) (t : ℝ≥0) :
    let μ := seedInputMeasure b d
    MemLp (compM f b d t) 2 μ ∧ (∫ w, compM f b d t w ^ 2 ∂μ) =
      disc ((b : ℝ) - d) t ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ), f s * cloneSecond b d (t - s) := by
  intro μ
  let X := populationAt f b d t
  have hV := seeded_variance t.coe_nonneg (hi _ t.coe_nonneg) (fun _ hu => hp _ hu.1) b d
  have hx : MemLp X 2 μ := hV.1
  have heq := comp_eq hi hp b d
  let M := compM f b d t
  let c := disc ((b : ℝ) - d) t
  have hm : M = fun w => c * (X w - meanZ f b d t) := congrFun heq t
  have h2 : MemLp M 2 μ := hm ▸ (hx.sub (memLp_const (meanZ f b d t))).const_mul c
  have hav : (∫ w, M w ∂μ) = 0 := by
    rw [hm, integral_const_mul, integral_sub (hx.integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    change c * ((∫ w, X w ∂μ) - (∫ w, X w ∂μ)) = 0; ring
  have hv : Var[M;μ] = c ^ 2 * Var[X;μ] := by rw [hm, variance_const_mul,
    variance_sub_const hx.aestronglyMeasurable]
  have hmv := variance_eq_sub h2
  rw [hav, zero_pow (by decide : 2 ≠ 0), sub_zero] at hmv
  refine ⟨h2, hmv.symm.trans (hv.trans (congrArg (c ^ 2 * ·) hV.2))⟩

private lemma prim_right {g : ℝ → ℝ} (hi : LocallyIntervalIntegrable g) (t : ℝ≥0) :
    ContinuousWithinAt (fun u : ℝ≥0 => prim g u) (Ici t) t := by
  let T := (t : ℝ) + 1
  have ht : 0 ≤ T := by dsimp [T]; linarith [t.coe_nonneg]
  have h := cont_prim ht (hi T ht)
  apply (h t (show (t : ℝ) ∈ Icc 0 T from ⟨t.coe_nonneg, by dsimp [T]; linarith⟩)).tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt.tendsto, ?_⟩
  have hlt : ∀ᶠ u : ℝ≥0 in 𝓝[Ici t] t, (u : ℝ) < T :=
    NNReal.continuous_coe.continuousWithinAt.tendsto.eventually_lt_const (by dsimp [T]; linarith)
  exact hlt.mono fun u hu => ⟨u.coe_nonneg, hu.le⟩

/-- The compensated process inherits almost-sure right continuity from the population. -/
lemma comp_right {b d : ℝ≥0} {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hg :
    ∀ᵐ w ∂seedInputMeasure b d, ∀ t, 0 ≤ t → ContinuousWithinAt (seededClones f b d w) (Ici t) t) :
    ∀ᵐ w ∂seedInputMeasure b d, ∀ t, ContinuousWithinAt (fun u => compM f b d u w) (Ici t) t := by
  let l := (b : ℝ) - d
  have hD : Continuous (disc l) := by unfold disc; fun_prop
  have hA := prim_right (g := fun s => disc l s * f s) (fun t ht =>
    (hi t ht).continuousOn_mul hD.continuousOn)
  filter_upwards [hg] with w hw t
  refine ((hD.comp NNReal.continuous_coe).continuousWithinAt.mul ?_).sub (hA t)
  exact (hw t t.coe_nonneg).comp NNReal.continuous_coe.continuousWithinAt (fun u hu => hu)

end

section
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal ENNReal

/-- The raw single-clone second moment has an exponential upper bound at any positive rate at
least twice the net growth rate. -/
lemma second_bound (b d : ℝ≥0) (K : ℝ) (hK : 0 < K) (hKl : 2 * ((b : ℝ) - d) ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, 0 ≤ u → cloneSecond b d u ≤ C * exp (K * u) := by
  let l := (b : ℝ) - d
  have hb := b.coe_nonneg
  have h1 (u : ℝ) (hu : 0 ≤ u) : 1 ≤ exp (K * u) := one_le_exp (mul_nonneg hK.le hu)
  rcases lt_trichotomy l 0 with hl | hl | hl
  · have hneg : 0 < -l := neg_pos.mpr hl
    refine ⟨1 + 2 * (b : ℝ) / (-l), by positivity, fun u hu => ?_⟩
    have he : exp (l * u) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hl.le hu)
    have harea : area l u ≤ 1 / (-l) := by
      unfold area; rw [ite_eq_right hl.ne, show (exp (l * u) - 1) / l =
        (1 - exp (l * u)) / (-l) by ring]; gcongr; linarith [exp_pos (l * u)]
    have hB : exp (l * u) * (1 + 2 * ((b : ℝ) * area l u)) ≤ 1 + 2 * (b : ℝ) / (-l) := by
      refine (mul_le_of_le_one_left (by positivity [area_nonneg l hu]) he).trans ?_
      simp only [div_eq_mul_inv] at harea ⊢; nlinarith [mul_le_mul_of_nonneg_left harea hb]
    exact hB.trans (le_mul_of_one_le_right (by positivity) (h1 u hu))
  · refine ⟨1 + 2 * (b : ℝ) / K, by positivity, fun u hu => ?_⟩
    change exp (l * u) * (1 + 2 * ((b : ℝ) * area l u)) ≤ _
    simp only [hl, zero_mul, exp_zero, one_mul, area, ↓reduceIte]
    have H := add_one_le_exp (K * u)
    have hscaled := mul_le_mul_of_nonneg_left (show u ≤
      exp (K * u) / K by rw [le_div_iff₀ hK]; linarith) (show 0 ≤ 2 * (b : ℝ) by positivity)
    simp only [div_eq_mul_inv] at hscaled ⊢; nlinarith only [hscaled, h1 u hu]
  · refine ⟨1 + 2 * (b : ℝ) / l, by positivity, fun u hu => ?_⟩
    have h2 : exp (l * u) ^ 2 ≤ exp (K * u) := by
      rw [← exp_nat_mul, exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hKl hu]
    have hE : 1 ≤ exp (l * u) := one_le_exp (mul_nonneg hl.le hu)
    have ha : area l u ≤ exp (l * u) / l :=
      by unfold area; rw [ite_eq_right hl.ne']; gcongr; linarith
    change exp (l * u) * (1 + 2 * ((b : ℝ) * area l u)) ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + 2 * (b : ℝ) / l))
    have hquad : exp (l * u) ≤ exp (l * u) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hE (exp_pos (l * u)).le]
    simp only [div_eq_mul_inv] at ha ⊢
    nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg (by positivity : 0 ≤ 2 *
      (b : ℝ)) (exp_pos (l * u)).le)]

private lemma variance_envelope {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) (hp : ∀ u, 0 ≤ u →
    0 ≤ f u) (b d : ℝ≥0) {K : ℝ} (hK : 0 < K)
    (hKl : 2 * ((b : ℝ) - d) ≤ K) (hI : IntegrableOn (fun u => disc K u * f u) (Ioi 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ≥0, (∫ w, compM f b d T w ^ 2 ∂seedInputMeasure b d) ≤ B *
      exp ((K - 2 * ((b : ℝ) - d)) * T) := by
  let l := (b : ℝ) - d
  let g := fun u => disc K u * f u
  let J := ∫ u in Ioi 0, g u
  have hnn : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g u :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => mul_nonneg (exp_pos _).le (hp _ hu.le)
  obtain ⟨C, hC, hbound⟩ := second_bound b d K hK hKl
  refine ⟨C * J, mul_nonneg hC.le (integral_nonneg_of_ae hnn), fun T => ?_⟩
  have hj : (∫ u in (0 : ℝ)..(T : ℝ), g u) ≤ J := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg]; exact setIntegral_mono_set hI hnn
      (.of_forall fun _ hu => hu.1)
  have hcomp : ∀ u ∈ Icc 0 (T : ℝ), f u * cloneSecond b d (T - u) ≤ (C * exp (K * T)) * g u := by
    intro u hu
    have hfac : exp (K * (T - u)) = exp (K * T) * disc K u :=
      by unfold disc; rw [← exp_add]; congr 1; ring
    have he := mul_le_mul_of_nonneg_left (hbound (T - u) (sub_nonneg.mpr hu.2)) (hp _ hu.1)
    rw [hfac] at he; unfold g; linarith only [he]
  have hAc : Continuous (area l) := continuous_iff_continuousAt.2 fun t =>
    (area_deriv _ _).continuousAt
  have hsc : Continuous (fun u : ℝ => cloneSecond b d (T - u)) :=
    by unfold cloneSecond; change Continuous (fun u : ℝ => exp (l * (T - u)) *
    (1 + 2 * ((b : ℝ) * area l (T - u)))); fun_prop (disch := assumption)
  have hle := intervalIntegral.integral_mono_on T.coe_nonneg
    ((hi T T.coe_nonneg).mul_continuousOn hsc.continuousOn)
    ((localDisc hi K T T.coe_nonneg).const_mul (C * exp (K * T))) hcomp
  rw [intervalIntegral.integral_const_mul] at hle
  have hprod : disc l T ^ 2 * exp (K * T) = exp ((K - 2 * l) * T) := by
    unfold disc; rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  rw [(comp_square hi hp b d T).2]
  change disc l T ^ 2 * _ ≤ (C * J) * _
  calc
    _ ≤ disc l T ^ 2 * ((C * exp (K * T)) * J) := mul_le_mul_of_nonneg_left
      (hle.trans (mul_le_mul_of_nonneg_left hj (mul_pos hC (exp_pos _)).le)) (sq_nonneg _)
    _ = (C * J) * (disc l T ^ 2 * exp (K * T)) := by ring
    _ = _ := by rw [hprod]

end

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal ENNReal

/-- Net exponential growth rate of one clone. -/
abbrev lrate (b d : ℝ≥0) := (b : ℝ) - d
/-- The deterministic source is right-continuous at every nonnegative time. -/
abbrev RightContinuousSource (f : ℝ → ℝ) := ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t
/-- The deterministic source has a finite left limit at every strictly positive time. -/
abbrev HasSourceLeftLimits (f : ℝ → ℝ) := ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)
private lemma source_meas {f : ℝ → ℝ} (hr : RightContinuousSource f) (hl : HasSourceLeftLimits f) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  (extend_cadlag f hr hl).1.measurable.aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu => ite_eq_left hu.le)

/-- A limit at infinity established on nonnegative times also holds on the real line. -/
lemma from_nnreal {F : ℝ → ℝ} {x : ℝ} (h : Tendsto (fun t : ℝ≥0 => F t) atTop (𝓝 x)) :
    Tendsto F atTop (𝓝 x) := by
  apply (h.comp tendsto_real_toNNReal_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change F (t.toNNReal : ℝ) = _; rw [Real.coe_toNNReal t ht]

private lemma mart_inputs {f : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → 0 ≤ f t) (hr : RightContinuousSource f)
    (hl : HasSourceLeftLimits f) (b d : ℝ≥0) :
    Martingale (compM f b d) (seedFil (source_interval hr hl) b d) (seedInputMeasure b d) ∧
    RightContinuousPaths (compM f b d) (seedInputMeasure b d) ∧ ∀ t, MemLp (compM f b d t) 2
      (seedInputMeasure b d) := by
  let hi := source_interval hr hl
  refine ⟨comp_eq hi hp b d ▸ centered_martingale hi hp b d,
    comp_right hi ((ae_seeded_paths hp hr hl b d).mono fun _ hw => hw.1), fun t =>
    (comp_square hi hp b d t).1⟩

/-- When clones grow more slowly than the source, the population divided by the source weight has
deterministic limiting coefficient `x / (δ - λ)`. -/
lemma slow_limit {f : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → 0 ≤ f t) (hc : RightContinuousSource f) (hl :
    HasSourceLeftLimits f)
    {r δ x : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hlim : HasSourceGrowth f r δ x) (b d : ℝ≥0) (hlt :
      lrate b d < δ) :
    ∀ᵐ w ∂seedInputMeasure b d, Tendsto (fun t => seededClones f b d w t / weight r δ t) atTop
      (𝓝 (x / (δ - lrate b d))) := by
  let l := lrate b d; let hi := source_interval hc hl
  have hmax : max δ (2 * l) < 2 * δ := max_lt (by linarith) (by dsimp [l]; linarith)
  obtain ⟨K, h₁, h₂⟩ := exists_between hmax
  obtain ⟨hδK, hlK⟩ := max_lt_iff.mp h₁
  obtain ⟨B, hB, hE⟩ := variance_envelope hi hp b d (hδ.trans hδK) hlK.le
    (source_integrable hi (source_meas hc hl) hp hlim hδK)
  obtain ⟨hm, hrc, hL⟩ := mart_inputs hp hc hl b d
  have hn := ae_tendsto_div_weight hm hrc hL hB (sub_pos.mpr hlt) (show K - 2 * l < 2 *
    (δ - l) by linarith) hr hE
  have hd := (slow_mean hi hr hlt hlim).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [hn] with w hw
  apply from_nnreal
  have hsum := hw.add hd
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards with t
  change compM f b d t w / weight r (δ - l) t + sourceA f l t / weight r (δ - l) t = _
  unfold compM; change (disc l t * _ - sourceA f l t) / _ + sourceA f l t / _ = _
  rw [←add_div, sub_add_cancel]
  have he : exp (δ * t) = exp (l * t) * exp ((δ - l) * t) := by rw [← exp_add]; congr 1; ring
  simp only [disc, weight, exp_neg, he, div_eq_mul_inv, mul_inv]; ring

private lemma bounded_noise {f : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → 0 ≤ f t) (hc : RightContinuousSource f)
    (hl : HasSourceLeftLimits f)
    {r δ x : ℝ} (hδ : 0 < δ) (hlim : HasSourceGrowth f r δ x) (b d : ℝ≥0) (hfit : δ ≤ lrate b d) :
    ∃ W : SeedInput → ℝ, Integrable W (seedInputMeasure b d) ∧
      (∀ᵐ w ∂seedInputMeasure b d, Tendsto (fun t => compM f b d t w) atTop (𝓝 (W w))) ∧
      ∫ w, W w ∂seedInputMeasure b d = 0 := by
  let hi := source_interval hc hl
  have hδK : δ < 2 * lrate b d := by linarith
  obtain ⟨B, _, hB⟩ := variance_envelope hi hp b d (hδ.trans hδK) (K := 2 * lrate b d) le_rfl
    (source_integrable hi (source_meas hc hl) hp hlim hδK)
  obtain ⟨hm, hrc, hL⟩ := mart_inputs hp hc hl b d
  obtain ⟨W, hw, hconv, hmean⟩ := exists_ae_tendsto_of_bounded_energy hm hrc hL (B := B)
    (fun t => by simpa [lrate] using hB t)
  refine ⟨W, hw, hconv, tendsto_nhds_unique hmean ?_⟩
  have he (n : ℕ) : (∫ w, compM f b d n w ∂seedInputMeasure b d) = 0 := by
    rw [comp_eq hi hp]; unfold centered; simp only [NNReal.coe_natCast]
    rw [integral_const_mul, integral_sub (seeded_mean (Nat.cast_nonneg n) (hi _ (Nat.cast_nonneg n))
      (fun _ hu => hp _ hu.1) b d).1 (integrable_const _)]
    simp [meanZ]
  simpa only [he] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))

/-- At equal clone and source growth rates the population has deterministic limiting coefficient
`x / (r + 1)`. -/
lemma critical_limit {f : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → 0 ≤ f t) (hc : RightContinuousSource f) (hl :
    HasSourceLeftLimits f)
    {r δ x : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hlim : HasSourceGrowth f r δ x) (b d : ℝ≥0) (he :
      lrate b d = δ) :
    ∀ᵐ w ∂seedInputMeasure b d, Tendsto (fun t : ℝ => seededClones f b d w t / (t ^ (r + 1) *
      exp (δ * t))) atTop (𝓝 (x / (r + 1))) := by
  obtain ⟨W, _, hw, _⟩ := bounded_noise hp hc hl hδ hlim b d he.ge
  have hcoe := NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := ℝ≥0) (x := atTop))
  have hd := (critical_mean (source_interval hc hl) hr hlim).comp hcoe
  filter_upwards [hw] with w hM
  have hlim := (hM.div_atTop ((tendsto_rpow_atTop (by linarith : 0 < r + 1)).comp hcoe)).add hd
  rw [zero_add] at hlim
  apply from_nnreal
  apply hlim.congr'
  filter_upwards with t
  change compM f b d t w / ((t : ℝ) ^ (r + 1)) + sourceA f δ t / _ = _
  change (disc (lrate b d) t * _ - sourceA f (lrate b d) t) / _ + _ = _
  simp only [id_eq]; rw [he, ←add_div,
    sub_add_cancel]; unfold disc; rw [exp_neg]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- When clones grow faster than the source, discounting the total count gives an almost-sure
integrable limit whose mean is the infinite-horizon discounted source. -/
lemma fast_limit {f : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → 0 ≤ f t) (hc : RightContinuousSource f) (hl :
    HasSourceLeftLimits f)
    {r δ x : ℝ} (hδ : 0 < δ) (hlim : HasSourceGrowth f r δ x) (b d : ℝ≥0) (hfit : δ < lrate b d) :
    ∃ V : SeedInput → ℝ, (∀ᵐ w ∂seedInputMeasure b d,
      Tendsto (fun t : ℝ => seededClones f b d w t / exp (lrate b d * t)) atTop (𝓝 (V w))) ∧
      Integrable V (seedInputMeasure b d) ∧ (∫ w, V w ∂seedInputMeasure b d) = ∫ u in Ioi 0,
        disc (lrate b d) u * f u := by
  obtain ⟨W, hW, hw, hmean⟩ := bounded_noise hp hc hl hδ hlim b d hfit.le
  let J := ∫ u in Ioi 0, disc (lrate b d) u * f u
  have hA := intervalIntegral_tendsto_integral_Ioi 0 (source_integrable (source_interval hc hl)
    (source_meas hc hl) hp hlim hfit)
    (NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := ℝ≥0) (x := atTop)))
  refine ⟨fun w => W w + J, ?_, hW.add (integrable_const J), ?_⟩
  · filter_upwards [hw] with w hM
    apply from_nnreal
    refine (hM.add hA).congr' ?_
    filter_upwards with t; change compM f b d t w + sourceA f (lrate b d) t = _
    unfold compM; rw [sub_add_cancel]; unfold disc; rw [exp_neg, div_eq_mul_inv, mul_comm]
  · rw [integral_add hW (integrable_const J), hmean, zero_add, integral_const, probReal_univ,
    one_smul]

end

end Domains.Biology.CancerGenomics.SequentialMutants.Seeded

end
