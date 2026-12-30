/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A single lineage in a recessive sweep

`lineageBeneficialProb_recessive` (Theorem 2, equation (3.6) of Ewing, Hermisson, Pfaffelhuber
and Rudolf 2011): for `h = 0` and recombination rates with `ρ_α / √α → κ ∈ (0, ∞)`, the mean
over a solution `X_α` of the martingale problem for `conditionedSweepDrift α 0` of
`lineageBeneficialProb ρ_α T*_α X_α T*_α`, with `T*_α = fixationTime X_α`, is asymptotically
equivalent to `E[e^{-κ √α T*_α}]` as `α → ∞`.

## Method

No stochastic calculus or continuous-time optional stopping is used, only the martingale
property at fixed times. For a `C²` function `f` with `L f ≥ w ≥ 0` on `[0, 1]`, the martingale
property gives `E ∫₀ᵗ w (X s) ds ≤ sup f - inf f` for every `t`, and Fatou's lemma extends this
to `E ∫₀^{T*} w (X s) ds`. With `b = conditionedSweepDrift α 0 ≥ (1 - x) (1 + α x²) / 2`, the
test functions

* `4 arctan (√α x) / √α`, with `L f ≥ 1 - x`,
* `2 log (1 + α x²) / α`, with `L f ≥ x (1 - x)`,
* `-64 α^{-3/4} (1 + ε - x)^{1/4}` (smoothed beyond `1`), with `L f ≥ 1` on `[1/2, 1 - ε]`,

give `E[T*] = O(1 / √α)` and `E ∫₀^{T*} X s ds = O(α^{-3/4})`. Writing
`lineageBeneficialProb ρ T* X T* = e^{-ρ T*} + ρ ∫₀^{T*} e^{-ρ s} X s ds`, the second term has
mean `O(α^{-1/4})`, the difference `e^{-ρ T*} - e^{-κ √α T*}` is uniformly
`O(|ρ / √α - κ|)`, and Jensen's inequality bounds `E[e^{-κ √α T*}]` below by a positive constant.

## References

* G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
  alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431,
  doi:10.1007/s00285-010-0382-4; arXiv:1005.5536v2, Theorem 2, equation (3.6) (not read; unverified).
-/

@[expose] public section

open MeasureTheory Filter Set Real Asymptotics ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (fixationProb diffusionGenerator)

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Measurability -/

private theorem measurableSet_hit {X : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun t => X t ω)
    (hm : ∀ t, Measurable (X t)) (c : ℝ≥0) :
    MeasurableSet {ω | ∃ s ≤ c, X s ω = 1} := by
  have heq : {ω | ∃ s ≤ c, X s ω = 1} = ⋂ k : ℕ, ⋃ q : ℚ,
      {ω | |X (min c (Real.toNNReal q)) ω - 1| < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨s, hsc, hs⟩ k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.1 ((hc ω).continuousAt (x := s)) _ hk
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (s : ℝ) < s + δ by linarith)
      refine ⟨q, ?_⟩
      have hq0 : (0 : ℝ) ≤ q := le_trans s.2 hq1.le
      have hd : dist (min c (Real.toNNReal q)) s < δ := by
        rw [NNReal.dist_eq, NNReal.coe_min, Real.coe_toNNReal _ hq0, abs_lt]
        have h1 : (s : ℝ) ≤ min (c : ℝ) q := le_min (by exact_mod_cast hsc) hq1.le
        have h2 : min (c : ℝ) q ≤ q := min_le_right _ _
        constructor <;> linarith
      have := hδs hd
      rwa [Real.dist_eq, hs] at this
    · intro h
      obtain ⟨s₀, hs₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := c)).exists_isMinOn
        ⟨0, left_mem_Icc.2 bot_le⟩
        (show Continuous fun t => |X t ω - 1| from
          continuous_abs.comp ((hc ω).sub continuous_const)).continuousOn
      refine ⟨s₀, hs₀.2, ?_⟩
      by_contra hne
      have hpos : 0 < |X s₀ ω - 1| := abs_pos.2 (sub_ne_zero.2 hne)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      obtain ⟨q, hq⟩ := h k
      have := isMinOn_iff.1 hmin _
        (show min c (Real.toNNReal q) ∈ Icc 0 c from ⟨bot_le, min_le_left _ _⟩)
      linarith
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q =>
    measurableSet_lt (continuous_abs.measurable.comp ((hm _).sub measurable_const))
      measurable_const

private theorem measurable_fixationTime {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous fun t => X t ω) (hm : ∀ t, Measurable (X t)) :
    Measurable (fixationTime X) := by
  refine measurable_of_Iic fun c => ?_
  have heq : fixationTime X ⁻¹' Iic c =
      {ω | ∃ s ≤ c, X s ω = 1} ∪ (⋃ n : ℕ, {ω | ∃ s ≤ (n : ℝ≥0), X s ω = 1})ᶜ := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, mem_compl_iff, mem_iUnion,
      not_exists]
    by_cases hZ : ∃ t, X t ω = 1
    · obtain ⟨t, ht⟩ := hZ
      have hcl : IsClosed {t | X t ω = 1} := isClosed_eq (hc ω) continuous_const
      have hmem : X (fixationTime X ω) ω = 1 := hcl.csInf_mem ⟨t, ht⟩ (OrderBot.bddBelow _)
      constructor
      · exact fun h => Or.inl ⟨_, h, hmem⟩
      · rintro (⟨s, hs, h1⟩ | h)
        · exact (csInf_le (OrderBot.bddBelow _) h1).trans hs
        · exact (h ⌈t⌉₊ t ⟨Nat.le_ceil t, ht⟩).elim
    · have hempty : {t | X t ω = 1} = ∅ := eq_empty_iff_forall_notMem.2 fun t ht => hZ ⟨t, ht⟩
      have h0 : fixationTime X ω = 0 := by
        simp only [fixationTime, hempty, NNReal.sInf_empty]
      refine ⟨fun _ => Or.inr fun n s hs => hZ ⟨s, hs.2⟩, fun _ => ?_⟩
      rw [h0]
      exact bot_le
  rw [heq]
  exact (measurableSet_hit hc hm c).union
    (MeasurableSet.iUnion fun n => measurableSet_hit hc hm _).compl

private theorem measurable_intervalIntegral {h : ℝ → Ω → ℝ}
    (hh : Measurable fun p : ℝ × Ω => h p.1 p.2) {τ : Ω → ℝ} (hτ : Measurable τ)
    (hτ0 : ∀ ω, 0 ≤ τ ω) : Measurable fun ω => ∫ s in (0 : ℝ)..τ ω, h s ω := by
  have heq : (fun ω => ∫ s in (0 : ℝ)..τ ω, h s ω) = fun ω =>
      ∫ s, {p : Ω × ℝ | p.2 ∈ Ioc 0 (τ p.1)}.indicator (fun p => h p.2 p.1) (ω, s) := by
    funext ω
    rw [intervalIntegral.integral_of_le (hτ0 ω), ← integral_indicator measurableSet_Ioc]
    congr 1
  rw [heq]
  have hm : StronglyMeasurable
      ({p : Ω × ℝ | p.2 ∈ Ioc 0 (τ p.1)}.indicator fun p => h p.2 p.1) := by
    refine StronglyMeasurable.indicator ?_ ?_
    · exact (hh.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hτ.comp measurable_fst))
  exact (hm.integral_prod_right' (ν := volume)).measurable

private theorem intervalIntegrable_of_bounded {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ s, |g s| ≤ B) (a c : ℝ) : IntervalIntegrable g volume a c :=
  ⟨Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hg.aestronglyMeasurable
      (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using hB s),
    Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hg.aestronglyMeasurable
      (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using hB s)⟩

/-! ### Fatou's lemma and Dynkin's formula -/

private theorem integrable_and_integral_le_of_tendsto {μ : Measure Ω} {g : ℕ → Ω → ℝ}
    {G : Ω → ℝ} {M : ℝ} (hg : ∀ n, Integrable (g n) μ) (hg0 : ∀ n ω, 0 ≤ g n ω)
    (hgM : ∀ n, ∫ ω, g n ω ∂μ ≤ M) (hlim : ∀ ω, Tendsto (fun n => g n ω) atTop (𝓝 (G ω))) :
    Integrable G μ ∧ ∫ ω, G ω ∂μ ≤ M := by
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => ge_of_tendsto' (hlim ω) fun n => hg0 n ω
  have hM0 : 0 ≤ M := (integral_nonneg (hg0 0)).trans (hgM 0)
  have hGm : AEStronglyMeasurable G μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hg n).aestronglyMeasurable)
      (ae_of_all _ hlim)
  have hlin : ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ ≤ ENNReal.ofReal M := by
    calc ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (g n ω)) atTop ∂μ :=
          lintegral_congr fun ω =>
            (((ENNReal.continuous_ofReal.tendsto _).comp (hlim ω)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (g n ω) ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hg n).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal M := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (ae_of_all _ (hg0 n))]
          exact ENNReal.ofReal_le_ofReal (hgM n)
  have hGi : Integrable G μ :=
    ⟨hGm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hG0)).2
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hGi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG0) hGm]
  exact ENNReal.toReal_le_of_le_ofReal hM0 hlin

private theorem integral_generator_le {b : ℝ → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ} (hX : IsWrightFisherDriftSolution b ℱ μ X)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f x - f y ≤ M) (t : ℝ≥0) :
    Integrable (fun ω => ∫ s in (0 : ℝ)..(t : ℝ),
        diffusionGenerator b (fun x => x * (1 - x)) f (X (Real.toNNReal s) ω)) μ ∧
      ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ),
        diffusionGenerator b (fun x => x * (1 - x)) f (X (Real.toNNReal s) ω)) ∂μ ≤ M := by
  have hmeas : ∀ t, Measurable (X t) := fun t => ((hX.2.2.1 t).mono (ℱ.le t)).measurable
  have hint : ∀ t, Integrable (fun ω => f (X t ω)) μ := fun t => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    exact Integrable.of_bound (hf.continuous.measurable.comp (hmeas t)).aestronglyMeasurable B
      (ae_of_all _ fun ω => hB _ (hX.1 t ω))
  have hM' := hX.2.2.2 f hf
  have h0 := hM'.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  simp only [setIntegral_univ, NNReal.coe_zero, intervalIntegral.integral_same, sub_self,
    integral_zero] at h0
  have hd : Integrable (fun ω => f (X t ω) - f (X 0 ω)) μ := (hint t).sub (hint 0)
  have hMt := hM'.integrable t
  have heq : (fun ω => ∫ s in (0 : ℝ)..(t : ℝ),
      diffusionGenerator b (fun x => x * (1 - x)) f (X (Real.toNNReal s) ω)) =
      fun ω => (f (X t ω) - f (X 0 ω)) - (f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ),
          diffusionGenerator b (fun x => x * (1 - x)) f (X (Real.toNNReal s) ω)) := by
    funext ω; ring
  rw [heq]
  refine ⟨hd.sub hMt, ?_⟩
  rw [integral_sub hd hMt, ← h0, sub_zero]
  calc ∫ ω, (f (X t ω) - f (X 0 ω)) ∂μ ≤ ∫ _ω, M ∂μ :=
        integral_mono hd (integrable_const _) fun ω => hM _ (hX.1 t ω) _ (hX.1 0 ω)
    _ = M := by simp

private theorem generator_bounded {b : ℝ → ℝ} (hb : Measurable b) {B : ℝ}
    (hbB : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Measurable (diffusionGenerator b (fun x => x * (1 - x)) f) ∧
      ∃ K, ∀ x ∈ Icc (0 : ℝ) 1, |diffusionGenerator b (fun x => x * (1 - x)) f x| ≤ K := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).1 hf |>.2.2
  have hd : Continuous (deriv f) := h1.continuous
  have hdd : Continuous (deriv (deriv f)) := h1.continuous_deriv le_rfl
  refine ⟨?_, ?_⟩
  · unfold diffusionGenerator
    exact ((by fun_prop : Measurable fun x : ℝ => x * (1 - x) / 2).mul hdd.measurable).add
      (hb.mul hd.measurable)
  obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨K₂, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdd.continuousOn (s := Icc (0 : ℝ) 1))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hbB 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨K₂ + B * K₁, fun x hx => ?_⟩
  have e1 := hK₁ x hx
  have e2 := hK₂ x hx
  rw [Real.norm_eq_abs] at e1 e2
  have ha : |x * (1 - x) / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
  unfold diffusionGenerator
  calc |x * (1 - x) / 2 * deriv (deriv f) x + b x * deriv f x|
      ≤ |x * (1 - x) / 2| * |deriv (deriv f) x| + |b x| * |deriv f x| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * K₂ + B * K₁ := by
        gcongr
        · exact hbB x hx
    _ = K₂ + B * K₁ := by ring

private theorem lt_one_of_lt_fixationTime {X : ℝ≥0 → Ω → ℝ}
    (hX01 : ∀ t ω, X t ω ∈ Icc (0 : ℝ) 1) {ω : Ω} {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < fixationTime X ω) : X (Real.toNNReal s) ω < 1 := by
  refine lt_of_le_of_ne (hX01 _ ω).2 fun h => ?_
  have h1 : fixationTime X ω ≤ Real.toNNReal s := csInf_le (OrderBot.bddBelow _) h
  have h2 : ((fixationTime X ω : ℝ≥0) : ℝ) ≤ s := by
    have := NNReal.coe_le_coe.2 h1
    rwa [Real.coe_toNNReal _ hs0] at this
  linarith

/-! ### The occupation bound -/

private theorem occupation_bound {b : ℝ → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ} (hX : IsWrightFisherDriftSolution b ℱ μ X)
    (hb : Measurable b) {B : ℝ} (hbB : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, ContDiff ℝ 2 (f n)) {M : ℝ}
    (hM : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f n x - f n y ≤ M)
    (w : ℕ → ℝ → ℝ) (hw : ∀ n, Measurable (w n)) (W : ℝ → ℝ) {C : ℝ}
    (hw0 : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w n x) (hwC : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, w n x ≤ C)
    (hwL : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      w n x ≤ diffusionGenerator b (fun x => x * (1 - x)) (f n) x)
    (hlim : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => w n x) atTop (𝓝 (W x))) :
    Integrable (fun ω => ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ),
        W (X (Real.toNNReal s) ω)) μ ∧
      ∫ ω, (∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), W (X (Real.toNNReal s) ω)) ∂μ ≤ M := by
  have hmeas : ∀ t, Measurable (X t) := fun t => ((hX.2.2.1 t).mono (ℱ.le t)).measurable
  have hjoint : Measurable fun p : ℝ × Ω => X (Real.toNNReal p.1) p.2 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hX.2.1
      fun t => (hX.2.2.1 t).mono (ℱ.le t)).measurable.comp
      (measurable_real_toNNReal.prodMap measurable_id)
  have hpath : ∀ ω, Continuous fun s : ℝ => X (Real.toNNReal s) ω := fun ω =>
    (hX.2.1 ω).comp continuous_real_toNNReal
  have hT : Measurable fun ω => (fixationTime X ω : ℝ) :=
    measurable_coe_nnreal_real.comp (measurable_fixationTime hX.2.1 hmeas)
  have hC0 : 0 ≤ C := (hw0 0 0 ⟨le_rfl, zero_le_one⟩).trans (hwC 0 0 ⟨le_rfl, zero_le_one⟩)
  have hwX : ∀ n ω s, w n (X (Real.toNNReal s) ω) ∈ Icc 0 C := fun n ω s =>
    ⟨hw0 n _ (hX.1 _ ω), hwC n _ (hX.1 _ ω)⟩
  have hwI : ∀ n ω (a c : ℝ), IntervalIntegrable (fun s => w n (X (Real.toNNReal s) ω))
      volume a c := fun n ω a c =>
    intervalIntegrable_of_bounded ((hw n).comp (hpath ω).measurable) (B := C)
      (fun s => by
        simp only [Function.comp_apply]
        rw [abs_of_nonneg (hwX n ω s).1]; exact (hwX n ω s).2) a c
  have hmI : ∀ n (τ : Ω → ℝ), Measurable τ → (∀ ω, 0 ≤ τ ω) →
      Measurable fun ω => ∫ s in (0 : ℝ)..τ ω, w n (X (Real.toNNReal s) ω) :=
    fun n τ hτ hτ0 => measurable_intervalIntegral (h := fun s ω => w n (X (Real.toNNReal s) ω))
      ((hw n).comp hjoint) hτ hτ0
  have hbnd : ∀ n ω (τ : ℝ), 0 ≤ τ →
      0 ≤ ∫ s in (0 : ℝ)..τ, w n (X (Real.toNNReal s) ω) ∧
        ∫ s in (0 : ℝ)..τ, w n (X (Real.toNNReal s) ω) ≤ C * τ := by
    intro n ω τ hτ
    refine ⟨intervalIntegral.integral_nonneg hτ fun s _ => (hwX n ω s).1, ?_⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ) (C := C)
      (f := fun s => w n (X (Real.toNNReal s) ω)) fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hwX n ω s).1]; exact (hwX n ω s).2
    rw [sub_zero, abs_of_nonneg hτ] at this
    exact (le_abs_self _).trans this
  set g : ℕ → Ω → ℝ := fun n ω =>
    ∫ s in (0 : ℝ)..min (n : ℝ) (fixationTime X ω : ℝ), w n (X (Real.toNNReal s) ω) with hg
  have hτn : ∀ (n : ℕ) ω, 0 ≤ min (n : ℝ) (fixationTime X ω : ℝ) := fun n ω =>
    le_min n.cast_nonneg (fixationTime X ω).2
  have hgi : ∀ n, Integrable (g n) μ := by
    intro n
    refine Integrable.of_bound (hmI n _ (measurable_const.min hT) (hτn n)).aestronglyMeasurable
      (C * n) (ae_of_all _ fun ω => ?_)
    obtain ⟨h1, h2⟩ := hbnd n ω _ (hτn n ω)
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC0)
  have hg0 : ∀ n ω, 0 ≤ g n ω := fun n ω => (hbnd n ω _ (hτn n ω)).1
  have hgM : ∀ n, ∫ ω, g n ω ∂μ ≤ M := by
    intro n
    have hhi : Integrable (fun ω => ∫ s in (0 : ℝ)..(n : ℝ), w n (X (Real.toNNReal s) ω)) μ := by
      refine Integrable.of_bound
        (hmI n _ measurable_const fun _ => n.cast_nonneg).aestronglyMeasurable (C * n)
        (ae_of_all _ fun ω => ?_)
      obtain ⟨h1, h2⟩ := hbnd n ω _ n.cast_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg h1]
      exact h2
    obtain ⟨hLm, K, hK⟩ := generator_bounded hb hbB (hf n)
    obtain ⟨hDi, hD⟩ := integral_generator_le hX (hf n) (hM n) (n : ℝ≥0)
    simp only [NNReal.coe_natCast] at hDi hD
    calc ∫ ω, g n ω ∂μ
        ≤ ∫ ω, (∫ s in (0 : ℝ)..(n : ℝ), w n (X (Real.toNNReal s) ω)) ∂μ := by
          refine integral_mono (hgi n) hhi fun ω => ?_
          exact intervalIntegral.integral_mono_interval le_rfl (hτn n ω) (min_le_left _ _)
            (ae_of_all _ fun s => (hwX n ω s).1) (hwI n ω _ _)
      _ ≤ ∫ ω, (∫ s in (0 : ℝ)..(n : ℝ), diffusionGenerator b (fun x => x * (1 - x)) (f n)
            (X (Real.toNNReal s) ω)) ∂μ := by
          refine integral_mono hhi hDi fun ω => ?_
          refine intervalIntegral.integral_mono_on n.cast_nonneg (hwI n ω _ _)
            (intervalIntegrable_of_bounded (hLm.comp (hpath ω).measurable) (B := K)
              (fun s => hK _ (hX.1 _ ω)) _ _) fun s _ => hwL n _ (hX.1 _ ω)
      _ ≤ M := hD
  refine integrable_and_integral_le_of_tendsto hgi hg0 hgM fun ω => ?_
  have hlim' : Tendsto (fun n => ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ),
      w n (X (Real.toNNReal s) ω)) atTop
      (𝓝 (∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), W (X (Real.toNNReal s) ω))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun n => ((hw n).comp (hpath ω).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun s _ => ?_) intervalIntegrable_const
      (ae_of_all _ fun s _ => hlim _ (hX.1 _ ω))
    rw [Real.norm_eq_abs, abs_of_nonneg (hwX n ω s).1]
    exact (hwX n ω s).2
  refine hlim'.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈(fixationTime X ω : ℝ)⌉₊] with n hn
  change _ = ∫ s in (0 : ℝ)..min (n : ℝ) (fixationTime X ω : ℝ), w n (X (Real.toNNReal s) ω)
  rw [min_eq_right ((Nat.le_ceil _).trans (by exact_mod_cast hn))]


private theorem measurable_of_solution {b : ℝ → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsWrightFisherDriftSolution b ℱ μ X) :
    Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2) ∧ Measurable fun ω => (fixationTime X ω : ℝ) :=
  ⟨(stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hX.2.1
      fun t => (hX.2.2.1 t).mono (ℱ.le t)).measurable,
    measurable_coe_nnreal_real.comp (measurable_fixationTime hX.2.1
      fun t => ((hX.2.2.1 t).mono (ℱ.le t)).measurable)⟩

/-! ### The conditioned recessive drift -/

private theorem sweepScaleDensity_zero (α y : ℝ) :
    sweepScaleDensity α 0 y = exp (-(α * y ^ 2)) := by
  simp [sweepScaleDensity]

private theorem sweepScale_zero_bounds {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    x * exp (-(α * x ^ 2)) ≤ sweepScale α 0 x ∧ sweepScale α 0 x ≤ x := by
  have hc : Continuous (sweepScaleDensity α 0) := continuous_sweepScaleDensity α 0
  constructor
  · have := intervalIntegral.integral_mono_on hx.le
      (intervalIntegrable_const (μ := volume) (c := exp (-(α * x ^ 2))))
      (hc.intervalIntegrable 0 x)
      fun y hy => by
        rw [sweepScaleDensity_zero]
        have : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
        exact exp_le_exp.2 (by nlinarith)
    simpa [sweepScale, intervalIntegral.integral_const] using this
  · have := intervalIntegral.integral_mono_on hx.le (hc.intervalIntegrable 0 x)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun y _ => by
        rw [sweepScaleDensity_zero]
        exact (exp_le_exp.2 (by nlinarith [sq_nonneg y] : -(α * y ^ 2) ≤ 0)).trans_eq exp_zero
    simpa [sweepScale] using this

private theorem conditionedSweepDrift_zero_bounds {α x : ℝ} (hα : 0 < α)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - x) * (1 + α * x ^ 2) / 2 ≤ conditionedSweepDrift α 0 x ∧
      conditionedSweepDrift α 0 x ≤ α + 1 := by
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · subst h0
    simp only [conditionedSweepDrift, ↓reduceIte]
    constructor <;> nlinarith
  · obtain ⟨hl, hu⟩ := sweepScale_zero_bounds hα hpos
    have hS : 0 < sweepScale α 0 x := lt_of_lt_of_le (mul_pos hpos (exp_pos _)) hl
    have hE1 : 1 - α * x ^ 2 ≤ exp (-(α * x ^ 2)) := by
      have := add_one_le_exp (-(α * x ^ 2)); linarith
    obtain ⟨r, hr⟩ : ∃ r, r = x * exp (-(α * x ^ 2)) / sweepScale α 0 x := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    have hrE : exp (-(α * x ^ 2)) ≤ r := by
      rw [hr, le_div_iff₀ hS]
      exact mul_le_mul_of_nonneg_left hu (exp_pos _).le |>.trans_eq (mul_comm _ _)
    have hr1 : r ≤ 1 := by rw [hr, div_le_one hS]; exact hl
    have heq : conditionedSweepDrift α 0 x = α * x ^ 2 * (1 - x) + (1 - x) * r := by
      simp only [conditionedSweepDrift, hpos.ne', ↓reduceIte, sweepDrift, sweepScaleDensity_zero,
        hr]
      ring
    rw [heq]
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    constructor
    · nlinarith [mul_nonneg h1x (by linarith : (0 : ℝ) ≤ 2 * r - (1 - α * x ^ 2))]
    · have hx2 : x ^ 2 * (1 - x) ≤ 1 := by nlinarith [hx.2]
      have h3 : (1 - x) * r ≤ 1 := by nlinarith
      nlinarith

private theorem measurable_conditionedSweepDrift (α h : ℝ) :
    Measurable (conditionedSweepDrift α h) := by
  have hS : Continuous (sweepScale α h) := by
    change Continuous fun x => ∫ y in (0 : ℝ)..x, sweepScaleDensity α h y
    exact intervalIntegral.continuous_primitive
      (fun a b => (continuous_sweepScaleDensity α h).intervalIntegrable a b) 0
  have hd : Continuous (sweepDrift α h) := by unfold sweepDrift; fun_prop
  unfold conditionedSweepDrift
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact hd.measurable.add ((((by fun_prop : Continuous fun x : ℝ => x * (1 - x)).mul
    (continuous_sweepScaleDensity α h)).measurable).div hS.measurable)

/-! ### Test functions -/

private theorem diffusionGenerator_eq {b a f g₁ : ℝ → ℝ} {x g₂ : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 x) (h₁ : ∀ y ∈ U, HasDerivAt f (g₁ y) y) (h₂ : HasDerivAt g₁ g₂ x) :
    diffusionGenerator b a f x = a x / 2 * g₂ + b x * g₁ x := by
  have hd : deriv f =ᶠ[𝓝 x] g₁ := Filter.eventually_of_mem hU fun y hy => (h₁ y hy).deriv
  unfold diffusionGenerator
  rw [hd.deriv_eq, h₂.deriv, (h₁ x (mem_of_mem_nhds hU)).deriv]

private theorem hasDerivAt_one_add_mul_sq (α y : ℝ) :
    HasDerivAt (fun x => 1 + α * x ^ 2) (α * (2 * y)) y := by
  simpa using ((hasDerivAt_pow 2 y).const_mul α).const_add 1

private theorem arctanTest_props {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ 2 (fun x => 4 * arctan (√α * x) / √α) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        4 * arctan (√α * x) / √α - 4 * arctan (√α * y) / √α ≤ 2 * π / √α) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, 1 - x ≤ diffusionGenerator (conditionedSweepDrift α 0)
        (fun x => x * (1 - x)) (fun x => 4 * arctan (√α * x) / √α) x := by
  have hs : 0 < √α := sqrt_pos.2 hα
  have hat : ContDiff ℝ 2 arctan := contDiff_arctan
  refine ⟨by fun_prop, fun x _ y hy => ?_, fun x hx => ?_⟩
  · have h1 : arctan (√α * x) < π / 2 := arctan_lt_pi_div_two _
    have h2 : 0 ≤ arctan (√α * y) := arctan_nonneg.2 (mul_nonneg hs.le hy.1)
    rw [div_sub_div_same, div_le_div_iff_of_pos_right hs]
    linarith
  have hD : ∀ y : ℝ, 0 < 1 + α * y ^ 2 := fun y => by positivity
  have h₁ : ∀ y ∈ (univ : Set ℝ), HasDerivAt (fun x => 4 * arctan (√α * x) / √α)
      (4 / (1 + α * y ^ 2)) y := by
    intro y _
    have h := (((hasDerivAt_id' y).const_mul √α).arctan.const_mul 4).div_const √α
    refine h.congr_deriv ?_
    rw [mul_pow, sq_sqrt hα.le]
    field_simp
  have h₂ : HasDerivAt (fun y => 4 / (1 + α * y ^ 2)) (-(8 * α * x) / (1 + α * x ^ 2) ^ 2) x := by
    refine ((hasDerivAt_const x (4 : ℝ)).fun_div (hasDerivAt_one_add_mul_sq α x)
      (hD x).ne').congr_deriv ?_
    ring
  rw [diffusionGenerator_eq univ_mem h₁ h₂]
  have hb := (conditionedSweepDrift_zero_bounds hα hx).1
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have hDx := hD x
  have h1 : 2 * (1 - x) ≤ conditionedSweepDrift α 0 x * (4 / (1 + α * x ^ 2)) := by
    calc 2 * (1 - x) = (1 - x) * (1 + α * x ^ 2) / 2 * (4 / (1 + α * x ^ 2)) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  have h4 : x * (1 - x) / 2 * (-(8 * α * x) / (1 + α * x ^ 2) ^ 2) =
      -((1 - x) * (4 * (α * x ^ 2) / (1 + α * x ^ 2) ^ 2)) := by
    field_simp; ring
  have h5 : 4 * (α * x ^ 2) / (1 + α * x ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - α * x ^ 2)]
  have h6 : (1 - x) * (4 * (α * x ^ 2) / (1 + α * x ^ 2) ^ 2) ≤ 1 - x := by
    calc (1 - x) * (4 * (α * x ^ 2) / (1 + α * x ^ 2) ^ 2) ≤ (1 - x) * 1 :=
          mul_le_mul_of_nonneg_left h5 h1x
      _ = 1 - x := mul_one _
  rw [h4]
  linarith

private theorem logTest_props {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ 2 (fun x => 2 * log (1 + α * x ^ 2) / α) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        2 * log (1 + α * x ^ 2) / α - 2 * log (1 + α * y ^ 2) / α ≤ 2 * log (1 + α) / α) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, x * (1 - x) ≤ diffusionGenerator (conditionedSweepDrift α 0)
        (fun x => x * (1 - x)) (fun x => 2 * log (1 + α * x ^ 2) / α) x := by
  have hD : ∀ y : ℝ, 0 < 1 + α * y ^ 2 := fun y => by positivity
  refine ⟨?_, fun x hx y hy => ?_, fun x hx => ?_⟩
  · have : ContDiff ℝ 2 (fun x => log (1 + α * x ^ 2)) :=
      (by fun_prop : ContDiff ℝ 2 fun x : ℝ => 1 + α * x ^ 2).log fun x => (hD x).ne'
    fun_prop
  · have h1 : log (1 + α * x ^ 2) ≤ log (1 + α) := by
      refine log_le_log (hD x) ?_
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith
    have h2 : 0 ≤ log (1 + α * y ^ 2) := log_nonneg (by nlinarith [sq_nonneg y])
    rw [div_sub_div_same, div_le_div_iff_of_pos_right hα]
    linarith
  have h₁ : ∀ y ∈ (univ : Set ℝ), HasDerivAt (fun x => 2 * log (1 + α * x ^ 2) / α)
      (4 * y / (1 + α * y ^ 2)) y := by
    intro y _
    have h := (((hasDerivAt_one_add_mul_sq α y).log (hD y).ne').const_mul 2).div_const α
    refine h.congr_deriv ?_
    field_simp
    ring
  have h₂ : HasDerivAt (fun y => 4 * y / (1 + α * y ^ 2))
      (4 * (1 - α * x ^ 2) / (1 + α * x ^ 2) ^ 2) x := by
    refine (((hasDerivAt_id' x).const_mul 4).fun_div (hasDerivAt_one_add_mul_sq α x)
      (hD x).ne').congr_deriv ?_
    ring
  rw [diffusionGenerator_eq univ_mem h₁ h₂]
  have hb := (conditionedSweepDrift_zero_bounds hα hx).1
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx.1 h1x
  have hDx := hD x
  have h1 : 2 * (x * (1 - x)) ≤ conditionedSweepDrift α 0 x * (4 * x / (1 + α * x ^ 2)) := by
    calc 2 * (x * (1 - x)) = (1 - x) * (1 + α * x ^ 2) / 2 * (4 * x / (1 + α * x ^ 2)) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by have := hx.1; positivity)
  have h4 : x * (1 - x) / 2 * (4 * (1 - α * x ^ 2) / (1 + α * x ^ 2) ^ 2) =
      x * (1 - x) * (2 * (1 - α * x ^ 2) / (1 + α * x ^ 2) ^ 2) := by
    field_simp
    ring
  have h5 : -(1 / 4) ≤ 2 * (1 - α * x ^ 2) / (1 + α * x ^ 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (α * x ^ 2 - 3)]
  have h6 : x * (1 - x) * (-(1 / 4)) ≤ x * (1 - x) * (2 * (1 - α * x ^ 2) / (1 + α * x ^ 2) ^ 2) :=
    mul_le_mul_of_nonneg_left h5 hxx
  rw [h4]
  linarith

/-- Smooth cut-off: the identity on `(-∞, 1 + ε / 3]`, and bounded by `1 + 2 ε / 3`. -/
private noncomputable def cutoff (ε x : ℝ) : ℝ :=
  x - (x - (1 + ε / 3)) * smoothTransition ((x - (1 + ε / 3)) / (ε / 3))

private noncomputable def quarterRoot (ε x : ℝ) : ℝ := √(√(1 + ε - x))

private noncomputable def rootTest (u ε x : ℝ) : ℝ := -(64 / u ^ 3) * quarterRoot ε (cutoff ε x)

private theorem cutoff_eq {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ 1 + ε / 3) : cutoff ε x = x := by
  have : smoothTransition ((x - (1 + ε / 3)) / (ε / 3)) = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  simp [cutoff, this]

private theorem cutoff_lt {ε : ℝ} (hε : 0 < ε) (x : ℝ) : cutoff ε x < 1 + ε := by
  rcases le_or_gt x (1 + ε / 3) with hx | hx
  · rw [cutoff_eq hε hx]; linarith
  have hs0 := smoothTransition.nonneg ((x - (1 + ε / 3)) / (ε / 3))
  rcases le_or_gt (1 : ℝ) ((x - (1 + ε / 3)) / (ε / 3)) with ht | ht
  · have := smoothTransition.one_of_one_le ht
    simp only [cutoff, this, mul_one]
    linarith
  · have hxa : x - (1 + ε / 3) < ε / 3 := by
      rwa [div_lt_one (by linarith)] at ht
    have : 0 ≤ (x - (1 + ε / 3)) * smoothTransition ((x - (1 + ε / 3)) / (ε / 3)) :=
      mul_nonneg (by linarith) hs0
    simp only [cutoff]
    linarith

private theorem contDiff_cutoff (ε : ℝ) : ContDiff ℝ 2 (cutoff ε) := by
  have hs : ContDiff ℝ 2 smoothTransition := smoothTransition.contDiff
  unfold cutoff
  fun_prop

private theorem quarterRoot_pos {ε y : ℝ} (hy : y < 1 + ε) : 0 < quarterRoot ε y :=
  sqrt_pos.2 (sqrt_pos.2 (by linarith))

private theorem quarterRoot_pow_four {ε y : ℝ} (hy : y ≤ 1 + ε) :
    quarterRoot ε y ^ 4 = 1 + ε - y := by
  have h1 : quarterRoot ε y ^ 2 = √(1 + ε - y) := sq_sqrt (sqrt_nonneg _)
  calc quarterRoot ε y ^ 4 = (quarterRoot ε y ^ 2) ^ 2 := by ring
    _ = 1 + ε - y := by rw [h1, sq_sqrt (by linarith)]

private theorem hasDerivAt_quarterRoot {ε y : ℝ} (hy : y < 1 + ε) :
    HasDerivAt (quarterRoot ε) (-1 / (4 * quarterRoot ε y ^ 3)) y := by
  have hw : 0 < 1 + ε - y := by linarith
  have h0 : HasDerivAt (fun y => 1 + ε - y) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (1 + ε)
  have h1 := h0.sqrt hw.ne'
  have h2 := h1.sqrt (sqrt_pos.2 hw).ne'
  have hq := quarterRoot_pos hy
  refine h2.congr_deriv ?_
  have hsq : √(1 + ε - y) = quarterRoot ε y ^ 2 := (sq_sqrt (sqrt_nonneg _)).symm
  change -1 / (2 * √(1 + ε - y)) / (2 * quarterRoot ε y) = -1 / (4 * quarterRoot ε y ^ 3)
  rw [hsq]
  field_simp
  ring

private theorem rootTest_props {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ContDiff ℝ 2 (rootTest u ε) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, rootTest u ε x - rootTest u ε y ≤ 128 / u ^ 3) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        diffusionGenerator (conditionedSweepDrift (u ^ 4) 0) (fun x => x * (1 - x))
          (rootTest u ε) x = x * (1 - x) / 2 * (12 / (u ^ 3 * quarterRoot ε x ^ 7)) +
            conditionedSweepDrift (u ^ 4) 0 x * (16 / (u ^ 3 * quarterRoot ε x ^ 3)) := by
  refine ⟨?_, fun x hx y hy => ?_, fun x hx => ?_⟩
  · have hq : ContDiffOn ℝ 2 (quarterRoot ε) (Iio (1 + ε)) := fun y hy => by
      have hy' : y < 1 + ε := hy
      have h1 : ContDiffAt ℝ 2 (fun y => √(1 + ε - y)) y :=
        (contDiffAt_const.sub contDiffAt_id).sqrt (by simp only [id]; exact (sub_pos.2 hy').ne')
      exact (h1.sqrt (sqrt_pos.2 (by linarith)).ne').contDiffWithinAt
    have := hq.comp_contDiff (contDiff_cutoff ε) fun x => cutoff_lt hε x
    exact contDiff_const.mul this
  · have hx' : cutoff ε x = x := cutoff_eq hε (by linarith [hx.2])
    have hy' : cutoff ε y = y := cutoff_eq hε (by linarith [hy.2])
    have hqx : 0 ≤ quarterRoot ε x := sqrt_nonneg _
    have hqy : quarterRoot ε y ≤ 2 := by
      have h4 := quarterRoot_pow_four (ε := ε) (y := y) (by linarith [hy.2])
      have : quarterRoot ε y ^ 4 ≤ 2 ^ 4 := by rw [h4]; nlinarith [hy.1]
      exact (pow_le_pow_iff_left₀ (sqrt_nonneg _) (by norm_num) (by norm_num)).1 this
    simp only [rootTest, hx', hy']
    have hk : 0 < 64 / u ^ 3 := by positivity
    have : 64 / u ^ 3 * quarterRoot ε y ≤ 64 / u ^ 3 * 2 :=
      mul_le_mul_of_nonneg_left hqy hk.le
    have h128 : 64 / u ^ 3 * 2 = 128 / u ^ 3 := by ring
    nlinarith [mul_nonneg hk.le hqx]
  · have hxa : x < 1 + ε / 3 := by linarith [hx.2]
    have h₁ : ∀ y ∈ Iio (1 + ε / 3), HasDerivAt (rootTest u ε)
        (16 / (u ^ 3 * quarterRoot ε y ^ 3)) y := by
      intro y hy
      have hy' : y < 1 + ε / 3 := hy
      have hq := quarterRoot_pos (ε := ε) (y := y) (by linarith)
      have h := (hasDerivAt_quarterRoot (ε := ε) (y := y) (by linarith)).const_mul (-(64 / u ^ 3))
      have heq : rootTest u ε =ᶠ[𝓝 y] fun z => -(64 / u ^ 3) * quarterRoot ε z := by
        filter_upwards [Iio_mem_nhds hy'] with z hz
        simp only [rootTest, cutoff_eq hε (le_of_lt hz)]
      refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
      field_simp
      ring
    have hq := quarterRoot_pos (ε := ε) (y := x) (by linarith)
    have hd := ((hasDerivAt_quarterRoot (ε := ε) (y := x) (by linarith)).pow 3).const_mul (u ^ 3)
    have h₂ : HasDerivAt (fun y => 16 / (u ^ 3 * quarterRoot ε y ^ 3))
        (12 / (u ^ 3 * quarterRoot ε x ^ 7)) x := by
      refine ((hasDerivAt_const x (16 : ℝ)).fun_div hd
        (mul_pos (pow_pos hu 3) (pow_pos hq 3)).ne').congr_deriv ?_
      norm_num
      field_simp
      ring
    exact diffusionGenerator_eq (Iio_mem_nhds hxa) h₁ h₂

private theorem rootTest_generator_ge {u ε x : ℝ} (hu : 0 < u) (hε : 0 < ε)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ x * (1 - x) / 2 * (12 / (u ^ 3 * quarterRoot ε x ^ 7)) +
        conditionedSweepDrift (u ^ 4) 0 x * (16 / (u ^ 3 * quarterRoot ε x ^ 3)) ∧
      (1 / 2 ≤ x → x ≤ 1 - ε → 1 ≤ x * (1 - x) / 2 * (12 / (u ^ 3 * quarterRoot ε x ^ 7)) +
        conditionedSweepDrift (u ^ 4) 0 x * (16 / (u ^ 3 * quarterRoot ε x ^ 3))) := by
  have hq := quarterRoot_pos (ε := ε) (y := x) (by linarith [hx.2])
  have hq4 := quarterRoot_pow_four (ε := ε) (y := x) (by linarith [hx.2])
  have hb := (conditionedSweepDrift_zero_bounds (α := u ^ 4) (by positivity) hx).1
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have hb0 : 0 ≤ conditionedSweepDrift (u ^ 4) 0 x :=
    le_trans (by have := hx.1; positivity) hb
  have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx.1 h1x
  refine ⟨by positivity, fun hx1 hx2 => ?_⟩
  set q := quarterRoot ε x with hqdef
  set p := u * q with hp
  have hp0 : 0 < p := mul_pos hu hq
  have eq1 : x * (1 - x) / 2 * (12 / (u ^ 3 * q ^ 7)) =
      6 * (x * (1 - x)) / q ^ 4 * (1 / p ^ 3) := by
    rw [hp]; field_simp; ring
  have eq2 : conditionedSweepDrift (u ^ 4) 0 x * (16 / (u ^ 3 * q ^ 3)) =
      16 * conditionedSweepDrift (u ^ 4) 0 x * (1 / p ^ 3) := by
    rw [hp]; field_simp
  have h1xq : q ^ 4 / 2 ≤ 1 - x := by linarith
  have k1 : 3 / 2 ≤ 6 * (x * (1 - x)) / q ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have : 1 / 2 * (q ^ 4 / 2) ≤ x * (1 - x) :=
      mul_le_mul hx1 h1xq (by positivity) hx.1
    nlinarith
  have k2 : p ^ 4 ≤ 16 * conditionedSweepDrift (u ^ 4) 0 x := by
    have hx2' : 1 / 4 ≤ x ^ 2 := by nlinarith
    have : (q ^ 4 / 2) * (u ^ 4 / 4) / 2 ≤ (1 - x) * (1 + u ^ 4 * x ^ 2) / 2 := by
      have h4 : u ^ 4 / 4 ≤ 1 + u ^ 4 * x ^ 2 := by nlinarith [pow_pos hu 4]
      have := mul_le_mul h1xq h4 (by positivity) h1x
      linarith
    have hp4 : p ^ 4 = u ^ 4 * q ^ 4 := by rw [hp]; ring
    nlinarith
  rw [eq1, eq2]
  have hA : 0 < 1 / p ^ 3 := by positivity
  rcases le_or_gt 1 p with hp1 | hp1
  · have : p ≤ 16 * conditionedSweepDrift (u ^ 4) 0 x * (1 / p ^ 3) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    have : 0 ≤ 6 * (x * (1 - x)) / q ^ 4 * (1 / p ^ 3) := by positivity
    nlinarith
  · have hA1 : 1 < 1 / p ^ 3 := by
      rw [lt_div_iff₀ (by positivity), one_mul]
      exact pow_lt_one₀ hp0.le hp1 (by norm_num)
    have : 3 / 2 * 1 ≤ 6 * (x * (1 - x)) / q ^ 4 * (1 / p ^ 3) :=
      mul_le_mul k1 hA1.le zero_le_one (by positivity)
    have : 0 ≤ 16 * conditionedSweepDrift (u ^ 4) 0 x * (1 / p ^ 3) := by positivity
    linarith


/-! ### Moment bounds for the fixation time -/

private theorem sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : √(√x) ^ 4 = x := by
  calc √(√x) ^ 4 = (√(√x) ^ 2) ^ 2 := by ring
    _ = x := by rw [sq_sqrt (sqrt_nonneg _), sq_sqrt hx]

private theorem log_one_add_le {α : ℝ} (hα : 1 ≤ α) : log (1 + α) ≤ 8 * √(√α) := by
  have hv0 : 0 < √(√(1 + α)) := sqrt_pos.2 (sqrt_pos.2 (by linarith))
  have hv4 := sqrt_sqrt_pow_four (x := 1 + α) (by linarith)
  have h1 : log (1 + α) = 4 * log (√(√(1 + α))) := by
    conv_lhs => rw [← hv4]
    rw [log_pow]
    norm_num
  have h2 : log (√(√(1 + α))) ≤ √(√(1 + α)) - 1 := log_le_sub_one_of_pos hv0
  have h3 : √(√(1 + α)) ≤ 2 * √(√α) := by
    rw [← pow_le_pow_iff_left₀ hv0.le (by positivity) (by norm_num : 4 ≠ 0), hv4, mul_pow,
      sqrt_sqrt_pow_four (by linarith)]
    linarith
  linarith

private theorem fixation_estimates {α : ℝ} (hα : 1 ≤ α) {ℱ : Filtration ℝ≥0 mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X) :
    Integrable (fun ω => (fixationTime X ω : ℝ)) μ ∧
      Integrable (fun ω => ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), X (Real.toNNReal s) ω) μ ∧
      ∫ ω, (∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), X (Real.toNNReal s) ω) ∂μ ≤
        160 / √(√α) ^ 3 ∧
      ∫ ω, (fixationTime X ω : ℝ) ∂μ ≤ 2 * π / √(√α) ^ 2 + 160 / √(√α) ^ 3 := by
  have hα0 : 0 < α := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = √(√α) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 < u := by rw [hu]; exact sqrt_pos.2 (sqrt_pos.2 hα0)
  have hu4 : u ^ 4 = α := by rw [hu]; exact sqrt_sqrt_pow_four hα0.le
  have hsq : √α = u ^ 2 := by rw [hu, sq_sqrt (sqrt_nonneg _)]
  have hb := measurable_conditionedSweepDrift α 0
  have hbB : ∀ x ∈ Icc (0 : ℝ) 1, |conditionedSweepDrift α 0 x| ≤ α + 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := conditionedSweepDrift_zero_bounds hα0 hx
    have : 0 ≤ (1 - x) * (1 + α * x ^ 2) / 2 :=
      div_nonneg (mul_nonneg (by linarith [hx.2]) (by positivity)) (by norm_num)
    rw [abs_of_nonneg (this.trans h1)]
    exact h2
  -- the three occupation bounds
  obtain ⟨fa_cd, fa_osc, fa_gen⟩ := arctanTest_props hα0
  obtain ⟨hGa, hEa⟩ := occupation_bound hX hb hbB (fun _ x => 4 * arctan (√α * x) / √α)
    (fun _ => fa_cd) (fun _ => fa_osc) (fun _ x => 1 - x) (fun _ => by fun_prop)
    (fun x => 1 - x) (C := 1) (fun _ x hx => by linarith [hx.2])
    (fun _ x hx => by linarith [hx.1]) (fun _ x hx => fa_gen x hx)
    (fun x _ => tendsto_const_nhds)
  obtain ⟨fb_cd, fb_osc, fb_gen⟩ := logTest_props hα0
  obtain ⟨hGb, hEb⟩ := occupation_bound hX hb hbB (fun _ x => 2 * log (1 + α * x ^ 2) / α)
    (fun _ => fb_cd) (fun _ => fb_osc) (fun _ x => x * (1 - x)) (fun _ => by fun_prop)
    (fun x => x * (1 - x)) (C := 1) (fun _ x hx => mul_nonneg hx.1 (by linarith [hx.2]))
    (fun _ x hx => by nlinarith [hx.1, hx.2]) (fun _ x hx => fb_gen x hx)
    (fun x _ => tendsto_const_nhds)
  have hX' : IsWrightFisherDriftSolution (conditionedSweepDrift (u ^ 4) 0) ℱ μ X := by
    rw [hu4]; exact hX
  have hbB' : ∀ x ∈ Icc (0 : ℝ) 1, |conditionedSweepDrift (u ^ 4) 0 x| ≤ α + 1 := by
    rw [hu4]; exact hbB
  have hεn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) ≤ 1 := fun n =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩
  obtain ⟨hGc, hEc⟩ := occupation_bound hX' (measurable_conditionedSweepDrift _ 0) hbB'
    (fun n => rootTest u (1 / ((n : ℝ) + 2)))
    (fun n => (rootTest_props hu0 (hεn n).1 (hεn n).2).1) (M := 128 / u ^ 3)
    (fun n => (rootTest_props hu0 (hεn n).1 (hεn n).2).2.1)
    (fun n => (Icc (1 / 2 : ℝ) (1 - 1 / ((n : ℝ) + 2))).indicator fun _ => (1 : ℝ))
    (fun n => measurable_const.indicator measurableSet_Icc)
    ((Ico (1 / 2 : ℝ) 1).indicator fun _ => (1 : ℝ)) (C := 1)
    (fun n x _ => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun n x _ => indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one))
    (fun n x hx => by
      rw [(rootTest_props hu0 (hεn n).1 (hεn n).2).2.2 x hx]
      obtain ⟨g0, g1⟩ := rootTest_generator_ge hu0 (hεn n).1 hx
      by_cases hm : x ∈ Icc (1 / 2 : ℝ) (1 - 1 / ((n : ℝ) + 2))
      · rw [indicator_of_mem hm]; exact g1 hm.1 hm.2
      · rw [indicator_of_notMem hm]; exact g0)
    (fun x hx => by
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_ge x 1 with hx1 | hx1
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hx1)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        by_cases hx2 : 1 / 2 ≤ x
        · rw [indicator_of_mem (show x ∈ Ico (1 / 2 : ℝ) 1 from ⟨hx2, hx1⟩),
            indicator_of_mem (show x ∈ Icc (1 / 2 : ℝ) (1 - 1 / ((n : ℝ) + 2)) from
              ⟨hx2, by linarith⟩)]
        · rw [indicator_of_notMem (show x ∉ Ico (1 / 2 : ℝ) 1 from fun h => hx2 h.1),
            indicator_of_notMem (show x ∉ Icc (1 / 2 : ℝ) (1 - 1 / ((n : ℝ) + 2)) from
              fun h => hx2 h.1)]
      · filter_upwards with n
        have hpos := (hεn n).1
        rw [indicator_of_notMem (show x ∉ Ico (1 / 2 : ℝ) 1 from fun h => by linarith [h.2]),
          indicator_of_notMem (show x ∉ Icc (1 / 2 : ℝ) (1 - 1 / ((n : ℝ) + 2)) from
            fun h => by linarith [h.2])])
  -- the integral of the path up to the fixation time
  obtain ⟨hj, hT⟩ := measurable_of_solution hX
  have hjr : Measurable fun p : ℝ × Ω => X (Real.toNNReal p.1) p.2 :=
    hj.comp (measurable_real_toNNReal.prodMap measurable_id)
  have hpath : ∀ ω, Continuous fun s : ℝ => X (Real.toNNReal s) ω := fun ω =>
    (hX.2.1 ω).comp continuous_real_toNNReal
  have hQm : Measurable fun ω => ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), X (Real.toNNReal s) ω :=
    measurable_intervalIntegral (h := fun s ω => X (Real.toNNReal s) ω) hjr hT
      fun ω => (fixationTime X ω).2
  have hQ0 : ∀ ω, 0 ≤ ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), X (Real.toNNReal s) ω :=
    fun ω => intervalIntegral.integral_nonneg (fixationTime X ω).2 fun s _ => (hX.1 _ ω).1
  have hQle : ∀ ω, ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), X (Real.toNNReal s) ω ≤
      2 * (∫ s in (0 : ℝ)..(fixationTime X ω : ℝ),
        X (Real.toNNReal s) ω * (1 - X (Real.toNNReal s) ω)) +
      ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ),
        (Ico (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (X (Real.toNNReal s) ω) := by
    intro ω
    have hT0 : (0 : ℝ) ≤ fixationTime X ω := (fixationTime X ω).2
    have i1 : IntervalIntegrable (fun s => X (Real.toNNReal s) ω) volume 0
        (fixationTime X ω : ℝ) := (hpath ω).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => X (Real.toNNReal s) ω * (1 - X (Real.toNNReal s) ω))
        volume 0 (fixationTime X ω : ℝ) :=
      ((hpath ω).mul (continuous_const.sub (hpath ω))).intervalIntegrable _ _
    have i3 : IntervalIntegrable
        (fun s => (Ico (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (X (Real.toNNReal s) ω))
        volume 0 (fixationTime X ω : ℝ) :=
      intervalIntegrable_of_bounded
        ((measurable_const.indicator measurableSet_Ico).comp (hpath ω).measurable) (B := 1)
        (fun s => by
          simp only [Function.comp_apply]
          rw [abs_le]
          constructor
          · exact le_trans (by norm_num) (indicator_nonneg (fun _ _ => zero_le_one) _)
          · exact indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)) _ _
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ ({(fixationTime X ω : ℝ)} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
    calc ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), X (Real.toNNReal s) ω
        ≤ ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ),
          (2 * (X (Real.toNNReal s) ω * (1 - X (Real.toNNReal s) ω)) +
            (Ico (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (X (Real.toNNReal s) ω)) := by
          refine intervalIntegral.integral_mono_ae_restrict hT0 i1 ((i2.const_mul 2).add i3) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with s hs hsT
          have hlt : s < fixationTime X ω := lt_of_le_of_ne hs.2 fun h => hsT h
          have hX1 := lt_one_of_lt_fixationTime hX.1 hs.1 hlt
          have hX0 := (hX.1 (Real.toNNReal s) ω).1
          by_cases h2 : 1 / 2 ≤ X (Real.toNNReal s) ω
          · rw [indicator_of_mem (show X (Real.toNNReal s) ω ∈ Ico (1 / 2 : ℝ) 1 from ⟨h2, hX1⟩)]
            nlinarith
          · rw [indicator_of_notMem (show X (Real.toNNReal s) ω ∉ Ico (1 / 2 : ℝ) 1 from
              fun h => h2 h.1)]
            nlinarith
      _ = _ := by
          rw [intervalIntegral.integral_add (i2.const_mul 2) i3,
            intervalIntegral.integral_const_mul]
  have hTeq : ∀ ω, (fixationTime X ω : ℝ) =
      (∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), (1 - X (Real.toNNReal s) ω)) +
        ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), X (Real.toNNReal s) ω := by
    intro ω
    have i1 : IntervalIntegrable (fun s => 1 - X (Real.toNNReal s) ω) volume 0
        (fixationTime X ω : ℝ) := (continuous_const.sub (hpath ω)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => X (Real.toNNReal s) ω) volume 0
        (fixationTime X ω : ℝ) := (hpath ω).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add i1 i2]
    simp
  have hdom := (hGb.const_mul 2).add hGc
  have hQi : Integrable (fun ω => ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ),
      X (Real.toNNReal s) ω) μ :=
    Integrable.mono' hdom hQm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hQ0 ω)]; exact hQle ω)
  have hTi : Integrable (fun ω => (fixationTime X ω : ℝ)) μ :=
    (hGa.add hQi).congr (ae_of_all _ fun ω => (hTeq ω).symm)
  have hlog : log (1 + α) ≤ 8 * u := by rw [hu]; exact log_one_add_le hα
  have hb2 : 2 * log (1 + α) / α ≤ 16 / u ^ 3 := by
    rw [div_le_div_iff₀ hα0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ u ^ 3)]
  have hEQ : ∫ ω, (∫ s in (0 : ℝ)..(fixationTime X ω : ℝ), X (Real.toNNReal s) ω) ∂μ ≤
      160 / u ^ 3 := by
    calc _ ≤ ∫ ω, (2 * (∫ s in (0 : ℝ)..(fixationTime X ω : ℝ),
            X (Real.toNNReal s) ω * (1 - X (Real.toNNReal s) ω)) +
          ∫ s in (0 : ℝ)..(fixationTime X ω : ℝ),
            (Ico (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (X (Real.toNNReal s) ω)) ∂μ :=
          integral_mono hQi hdom hQle
      _ = 2 * (∫ ω, (∫ s in (0 : ℝ)..(fixationTime X ω : ℝ),
            X (Real.toNNReal s) ω * (1 - X (Real.toNNReal s) ω)) ∂μ) +
          ∫ ω, (∫ s in (0 : ℝ)..(fixationTime X ω : ℝ),
            (Ico (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (X (Real.toNNReal s) ω)) ∂μ := by
          rw [integral_add (hGb.const_mul 2) hGc, integral_const_mul]
      _ ≤ 2 * (16 / u ^ 3) + 128 / u ^ 3 := by linarith
      _ = 160 / u ^ 3 := by ring
  refine ⟨hTi, hQi, hEQ, ?_⟩
  rw [integral_congr_ae (ae_of_all _ hTeq), integral_add hGa hQi, ← hsq]
  linarith

private theorem lineageBeneficialProb_bounds {ρ T : ℝ} (hρ : 0 ≤ ρ) (hT : 0 ≤ T) {x : ℝ → ℝ}
    (hx : Continuous x) (hx0 : ∀ s, 0 ≤ x s) :
    exp (-(ρ * T)) ≤ lineageBeneficialProb ρ T x T ∧
      lineageBeneficialProb ρ T x T ≤ exp (-(ρ * T)) + ρ * ∫ s in (0 : ℝ)..T, x s := by
  have hc : Continuous fun r => exp (ρ * r) * x (T - r) := by fun_prop
  have hI0 : 0 ≤ ∫ r in (0 : ℝ)..T, exp (ρ * r) * x (T - r) :=
    intervalIntegral.integral_nonneg hT fun r _ => mul_nonneg (exp_pos _).le (hx0 _)
  have hE : exp (-(ρ * T)) * (∫ r in (0 : ℝ)..T, exp (ρ * r) * x (T - r)) ≤
      ∫ s in (0 : ℝ)..T, x s := by
    rw [← intervalIntegral.integral_const_mul]
    calc ∫ r in (0 : ℝ)..T, exp (-(ρ * T)) * (exp (ρ * r) * x (T - r))
        ≤ ∫ r in (0 : ℝ)..T, x (T - r) := by
          refine intervalIntegral.integral_mono_on hT
            ((continuous_const.mul hc).intervalIntegrable _ _)
            ((hx.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
            fun r hr => ?_
          have h1 : exp (-(ρ * T)) * exp (ρ * r) ≤ 1 := by
            rw [← exp_add]
            exact (exp_le_exp.2 (by nlinarith [hr.2] : -(ρ * T) + ρ * r ≤ 0)).trans_eq exp_zero
          calc exp (-(ρ * T)) * (exp (ρ * r) * x (T - r))
              = (exp (-(ρ * T)) * exp (ρ * r)) * x (T - r) := by ring
            _ ≤ 1 * x (T - r) := mul_le_mul_of_nonneg_right h1 (hx0 _)
            _ = x (T - r) := one_mul _
      _ = ∫ s in (0 : ℝ)..T, x s := by
          rw [intervalIntegral.integral_comp_sub_left]
          simp
  unfold lineageBeneficialProb
  constructor
  · have : 0 ≤ ρ * ∫ r in (0 : ℝ)..T, exp (ρ * r) * x (T - r) := mul_nonneg hρ hI0
    nlinarith [exp_pos (-(ρ * T))]
  · nlinarith [mul_le_mul_of_nonneg_left hE hρ]

private theorem abs_exp_neg_mul_sub_le {c₁ c₂ t : ℝ} (hc₂ : 0 < c₂) (hc₁ : c₂ / 2 ≤ c₁)
    (ht : 0 ≤ t) : |exp (-(c₁ * t)) - exp (-(c₂ * t))| ≤ 2 * |c₁ - c₂| / c₂ := by
  have key : ∀ c d : ℝ, 0 < c → c ≤ d →
      exp (-(c * t)) - exp (-(d * t)) ≤ (d - c) / c ∧ 0 ≤ exp (-(c * t)) - exp (-(d * t)) := by
    intro c d hc hcd
    have h1 : exp (-(d * t)) = exp (-(c * t)) * exp (-((d - c) * t)) := by
      rw [← exp_add]; ring_nf
    have h2 : 1 - (d - c) * t ≤ exp (-((d - c) * t)) := by
      have := add_one_le_exp (-((d - c) * t)); linarith
    have h3 : exp (-((d - c) * t)) ≤ 1 :=
      (exp_le_exp.2 (by nlinarith : -((d - c) * t) ≤ 0)).trans_eq exp_zero
    have h4 : c * t ≤ exp (c * t) := by have := add_one_le_exp (c * t); linarith
    have h5 : t * exp (-(c * t)) ≤ 1 / c := by
      rw [le_div_iff₀ hc]
      have h6 : exp (-(c * t)) * exp (c * t) = 1 := by rw [← exp_add]; simp
      nlinarith [mul_le_mul_of_nonneg_left h4 (exp_pos (-(c * t))).le]
    constructor
    · rw [h1]
      calc exp (-(c * t)) - exp (-(c * t)) * exp (-((d - c) * t))
          = exp (-(c * t)) * (1 - exp (-((d - c) * t))) := by ring
        _ ≤ exp (-(c * t)) * ((d - c) * t) :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = (d - c) * (t * exp (-(c * t))) := by ring
        _ ≤ (d - c) * (1 / c) := mul_le_mul_of_nonneg_left h5 (by linarith)
        _ = (d - c) / c := by ring
    · rw [h1]
      nlinarith [exp_pos (-(c * t))]
  rcases le_total c₁ c₂ with h | h
  · obtain ⟨k1, k2⟩ := key c₁ c₂ (by linarith) h
    rw [abs_of_nonneg k2, abs_of_nonpos (by linarith)]
    calc _ ≤ (c₂ - c₁) / c₁ := k1
      _ ≤ 2 * -(c₁ - c₂) / c₂ := by
          rw [div_le_div_iff₀ (by linarith) hc₂]
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c₂ - c₁)
            (by linarith : (0 : ℝ) ≤ 2 * c₁ - c₂)]
  · obtain ⟨k1, k2⟩ := key c₂ c₁ hc₂ h
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    calc _ = exp (-(c₂ * t)) - exp (-(c₁ * t)) := by ring
      _ ≤ (c₁ - c₂) / c₂ := k1
      _ ≤ 2 * (c₁ - c₂) / c₂ := (div_le_div_iff_of_pos_right hc₂).2 (by linarith)

private theorem exp_neg_ge (K y : ℝ) : exp (-K) * (1 + K - y) ≤ exp (-y) := by
  have h := add_one_le_exp (K - y)
  have : exp (-y) = exp (-K) * exp (K - y) := by rw [← exp_add]; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

private theorem measurable_lineage {b : ℝ → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsWrightFisherDriftSolution b ℱ μ X) (ρ : ℝ) :
    Measurable fun ω => lineageBeneficialProb ρ (fixationTime X ω)
      (fun t => X (Real.toNNReal t) ω) (fixationTime X ω) := by
  obtain ⟨hj, hT⟩ := measurable_of_solution hX
  have hh : Measurable fun p : ℝ × Ω =>
      exp (ρ * p.1) * X (Real.toNNReal ((fixationTime X p.2 : ℝ) - p.1)) p.2 :=
    (measurable_const.mul measurable_fst).exp.mul (hj.comp
      ((measurable_real_toNNReal.comp ((hT.comp measurable_snd).sub measurable_fst)).prodMk
        measurable_snd))
  have hI := measurable_intervalIntegral
    (h := fun r ω => exp (ρ * r) * X (Real.toNNReal ((fixationTime X ω : ℝ) - r)) ω) hh hT
    fun ω => (fixationTime X ω).2
  simp only [lineageBeneficialProb]
  exact (hT.const_mul ρ).neg.exp.mul ((hI.const_mul ρ).const_add 1)

end Helpers

set_option linter.unusedVariables false in
/-- **A single lineage in a recessive sweep.** Let `h = 0`, `κ > 0` and let the recombination
rates `ρ_α` satisfy `ρ_α / √α → κ` as `α → ∞`. For every sample space `Ω` and every family of
filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such that, for every `α > 0`,
`X_α` solves the martingale problem for `conditionedSweepDrift α 0` with `X_α 0 = 0` almost
surely, write `T*_α = fixationTime X_α`. The probability that a lineage sampled in the
beneficial background at the end of the sweep is there at its start, the mean over `μ_α` of
`lineageBeneficialProb ρ_α T*_α X_α T*_α`, is asymptotically equivalent to
`E[exp (-κ √α T*_α)]`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 2, equation (3.6) (not read; unverified). -/
public theorem lineageBeneficialProb_recessive (κ : ℝ) (hκ : 0 < κ) (ρ : ℝ → ℝ)
    (hρ : Tendsto (fun α => ρ α / √α) atTop (𝓝 κ)) (Ω : Type) [mΩ : MeasurableSpace Ω]
    (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    (fun α => ∫ ω, lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α) ~[atTop]
      fun α => ∫ ω, exp (-(κ * (√α * fixationTime (X α) ω))) ∂μ α := by
  have hu : Tendsto (fun α : ℝ => √(√α)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  have key : ∀ᶠ α in atTop,
      |(∫ ω, lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
          (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α) -
        ∫ ω, exp (-(κ * (√α * fixationTime (X α) ω))) ∂μ α| ≤
          320 * κ / √(√α) + 2 * |ρ α / √α - κ| / κ ∧
        exp (-(10 * κ)) ≤ ∫ ω, exp (-(κ * (√α * fixationTime (X α) ω))) ∂μ α := by
    filter_upwards [eventually_ge_atTop 1, hu.eventually_ge_atTop 160,
      hρ.eventually (le_mem_nhds (by linarith : κ / 2 < κ)),
      hρ.eventually (ge_mem_nhds (by linarith : κ < 2 * κ))] with α hα1 hu160 hρ1 hρ2
    have := hμ α
    have hα0 : 0 < α := by linarith
    have hXα := hX α hα0
    obtain ⟨hTi, hQi, hEQ, hET⟩ := fixation_estimates hα1 hXα
    obtain ⟨u, hu⟩ : ∃ u, u = √(√α) := ⟨_, rfl⟩
    rw [← hu] at hEQ hET hu160 ⊢
    have hu0 : 0 < u := by rw [hu]; exact sqrt_pos.2 (sqrt_pos.2 hα0)
    have hsq : √α = u ^ 2 := by rw [hu, sq_sqrt (sqrt_nonneg _)]
    have hs0 : 0 < √α := sqrt_pos.2 hα0
    have hρ0 : κ * √α / 2 ≤ ρ α := by
      calc κ * √α / 2 = κ / 2 * √α := by ring
        _ ≤ ρ α := (le_div_iff₀ hs0).1 hρ1
    have hρ3 : ρ α ≤ 2 * κ * √α := (div_le_iff₀ hs0).1 hρ2
    have hc₂ : 0 < κ * √α := mul_pos hκ hs0
    have hρpos : 0 ≤ ρ α := le_trans (by positivity) hρ0
    obtain ⟨hj, hT⟩ := measurable_of_solution hXα
    have hpt : ∀ ω,
        |lineageBeneficialProb (ρ α) (fixationTime (X α) ω) (fun t => X α (Real.toNNReal t) ω)
            (fixationTime (X α) ω) - exp (-(κ * (√α * fixationTime (X α) ω)))| ≤
          ρ α * (∫ s in (0 : ℝ)..(fixationTime (X α) ω : ℝ), X α (Real.toNNReal s) ω) +
            2 * |ρ α - κ * √α| / (κ * √α) ∧
        0 ≤ lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
          (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∧
        lineageBeneficialProb (ρ α) (fixationTime (X α) ω) (fun t => X α (Real.toNNReal t) ω)
            (fixationTime (X α) ω) ≤
          1 + ρ α * (∫ s in (0 : ℝ)..(fixationTime (X α) ω : ℝ), X α (Real.toNNReal s) ω) := by
      intro ω
      have hT0 : (0 : ℝ) ≤ fixationTime (X α) ω := (fixationTime (X α) ω).2
      obtain ⟨l1, l2⟩ := lineageBeneficialProb_bounds (x := fun t => X α (Real.toNNReal t) ω)
        hρpos hT0 ((hXα.2.1 ω).comp continuous_real_toNNReal) (fun s => (hXα.1 _ ω).1)
      have l2' : lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
          (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ≤
          exp (-(ρ α * fixationTime (X α) ω)) +
            ρ α * ∫ s in (0 : ℝ)..(fixationTime (X α) ω : ℝ), X α (Real.toNNReal s) ω := l2
      have e1 := abs_exp_neg_mul_sub_le hc₂ hρ0 hT0
      have hG : exp (-(κ * (√α * fixationTime (X α) ω))) =
          exp (-(κ * √α * fixationTime (X α) ω)) := by ring_nf
      have hE1 : exp (-(ρ α * fixationTime (X α) ω)) ≤ 1 :=
        (exp_le_exp.2 (neg_nonpos.2 (mul_nonneg hρpos hT0))).trans_eq exp_zero
      refine ⟨?_, (exp_pos _).le.trans l1, by linarith⟩
      rw [hG]
      calc _ = |(lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
              (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) -
                exp (-(ρ α * fixationTime (X α) ω))) +
              (exp (-(ρ α * fixationTime (X α) ω)) -
                exp (-(κ * √α * fixationTime (X α) ω)))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add (by rw [abs_of_nonneg (by linarith)]; linarith) e1
    have hFi : Integrable (fun ω => lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω)) (μ α) :=
      Integrable.mono' ((integrable_const 1).add (hQi.const_mul (ρ α)))
        (measurable_lineage hXα (ρ α)).aestronglyMeasurable (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hpt ω).2.1]; exact (hpt ω).2.2)
    have hGi : Integrable (fun ω => exp (-(κ * (√α * fixationTime (X α) ω)))) (μ α) :=
      Integrable.of_bound ((hT.const_mul √α).const_mul κ).neg.exp.aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact (exp_le_exp.2 (neg_nonpos.2 (by positivity))).trans_eq exp_zero)
    have hEQ0 : 0 ≤ ∫ ω, (∫ s in (0 : ℝ)..(fixationTime (X α) ω : ℝ),
        X α (Real.toNNReal s) ω) ∂μ α :=
      integral_nonneg fun ω => intervalIntegral.integral_nonneg (fixationTime (X α) ω).2
        fun s _ => (hXα.1 _ ω).1
    have hD : 2 * |ρ α - κ * √α| / (κ * √α) = 2 * |ρ α / √α - κ| / κ := by
      have : ρ α - κ * √α = √α * (ρ α / √α - κ) := by field_simp
      rw [this, abs_mul, abs_of_pos hs0]
      field_simp
    constructor
    · rw [← integral_sub hFi hGi]
      calc _ ≤ ∫ ω, |lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
              (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) -
                exp (-(κ * (√α * fixationTime (X α) ω)))| ∂μ α :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, (ρ α * (∫ s in (0 : ℝ)..(fixationTime (X α) ω : ℝ),
              X α (Real.toNNReal s) ω) + 2 * |ρ α - κ * √α| / (κ * √α)) ∂μ α :=
            integral_mono (hFi.sub hGi).abs ((hQi.const_mul _).add (integrable_const _))
              fun ω => (hpt ω).1
        _ = ρ α * (∫ ω, (∫ s in (0 : ℝ)..(fixationTime (X α) ω : ℝ),
              X α (Real.toNNReal s) ω) ∂μ α) + 2 * |ρ α - κ * √α| / (κ * √α) := by
            rw [integral_add (hQi.const_mul _) (integrable_const _), integral_const_mul]
            simp
        _ ≤ 2 * κ * √α * (160 / u ^ 3) + 2 * |ρ α / √α - κ| / κ := by
            rw [hD]
            have := mul_le_mul hρ3 hEQ hEQ0 (by positivity)
            linarith
        _ = 320 * κ / u + 2 * |ρ α / √α - κ| / κ := by
            rw [hsq]; field_simp; ring
    · have hK : ∀ ω, exp (-(10 * κ)) * (1 + 10 * κ - κ * (√α * fixationTime (X α) ω)) ≤
          exp (-(κ * (√α * fixationTime (X α) ω))) := fun ω =>
        exp_neg_ge (10 * κ) (κ * (√α * fixationTime (X α) ω))
      have hpi := pi_le_four
      have hET' : κ * (√α * ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α) ≤ 10 * κ := by
        have h1 : √α * ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α ≤ 2 * π + 160 / u := by
          calc √α * ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α
              ≤ √α * (2 * π / u ^ 2 + 160 / u ^ 3) := mul_le_mul_of_nonneg_left hET hs0.le
            _ = 2 * π + 160 / u := by rw [hsq]; field_simp
        have h2 : 160 / u ≤ 1 := by rw [div_le_one hu0]; exact hu160
        have h3 : √α * ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α ≤ 10 := by linarith
        calc κ * (√α * ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α)
            ≤ κ * 10 := mul_le_mul_of_nonneg_left h3 hκ.le
          _ = 10 * κ := by ring
      have hlin : Integrable (fun ω => exp (-(10 * κ)) *
          (1 + 10 * κ - κ * (√α * fixationTime (X α) ω))) (μ α) :=
        ((integrable_const _).sub ((hTi.const_mul _).const_mul _)).const_mul _
      calc exp (-(10 * κ)) = exp (-(10 * κ)) * (1 + 10 * κ - 10 * κ) := by ring
        _ ≤ exp (-(10 * κ)) *
            (1 + 10 * κ - κ * (√α * ∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α)) :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = ∫ ω, exp (-(10 * κ)) * (1 + 10 * κ - κ * (√α * fixationTime (X α) ω)) ∂μ α := by
          rw [integral_const_mul, integral_sub (integrable_const _)
            ((hTi.const_mul _).const_mul _), integral_const_mul, integral_const_mul]
          simp
        _ ≤ _ := integral_mono hlin hGi hK
  have hdiff : Tendsto (fun α => (∫ ω, lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
      (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α) -
        ∫ ω, exp (-(κ * (√α * fixationTime (X α) ω))) ∂μ α) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (key.mono fun α h => (Real.norm_eq_abs _).trans_le h.1) ?_
    have h1 : Tendsto (fun α : ℝ => 320 * κ / √(√α)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hu
    have h2 : Tendsto (fun α => 2 * |ρ α / √α - κ| / κ) atTop (𝓝 0) := by
      have h3 : Tendsto (fun α => ρ α / √α - κ) atTop (𝓝 0) := by
        simpa using hρ.sub_const κ
      simpa using (h3.abs.const_mul 2).div_const κ
    simpa using h1.add h2
  refine ((isLittleO_one_iff ℝ).2 hdiff).trans_isBigO ?_
  refine IsBigO.of_bound (exp (10 * κ)) (key.mono fun α h => ?_)
  rw [norm_one, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (exp_pos _) h.2)]
  calc (1 : ℝ) = exp (10 * κ) * exp (-(10 * κ)) := by rw [← exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2 (exp_pos _).le

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
