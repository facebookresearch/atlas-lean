/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BSDE
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Probability.BrownianQuadraticVariation
import MathlibExt.Probability.ItoIntegralContinuous
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import MathlibExt.Probability.BrownianHittingTime
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import MathlibExt.Probability.SDE.TimeIntegrals
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Comparison for one-dimensional backward stochastic differential equations

`MathlibExt.Probability.BSDEWanted.bsde_comparison` shows that ordered generators and terminal
values give ordered solutions almost surely at each time. Starting at a fixed time, the proof
stops a continuous version of the solution difference at its first zero or the terminal time.
An energy estimate and a backward Grönwall inequality force its squared positive part to have
expectation zero.

See S. Peng, *Backward stochastic differential equation, nonlinear expectation and
their applications*, Proceedings of the International Congress of Mathematicians 2010, Vol. I,
pp. 393–432, Hindustan Book Agency, 2010, Theorem 1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BSDE
open Set Filter
open MathlibExt.Probability.ContinuousOptionalStoppingWanted
open scoped NNReal ENNReal Topology

namespace MathlibExt.Probability.BSDEWanted

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}

/-! ## Augmented filtration and generator order -/

@[instance_reducible]
private def aePast {ambient : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (P : @Measure Ω ambient) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ u, MeasurableSet[m] u ∧ s =ᵐ[P] u
  measurableSet_empty := ⟨∅, MeasurableSet.empty, ae_eq_empty.mpr measure_empty⟩
  measurableSet_compl := by
    rintro s ⟨u, hu, he⟩
    exact ⟨uᶜ, hu.compl, he.compl⟩
  measurableSet_iUnion := by
    intro s hs
    choose u hu he using hs
    refine ⟨⋃ n, u n, MeasurableSet.iUnion hu, ?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hω
    simp only [Set.mem_iUnion]
    exact exists_congr hω

private lemma augmented_adapted (hF : IsAugmentedBrownianFiltration P F B) :
    Adapted F B := by
  intro t
  apply Measurable.of_comap_le
  rw [hF t]
  exact (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (B s) inferInstance)
    t le_rfl).trans le_sup_left

set_option maxHeartbeats 1000000 in
-- Independence uses the measurable-space structure of the augmented filtration.
private lemma augmented_indep [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P := by
  have hBm (u : ℝ≥0) : Measurable (B u) :=
    (augmented_adapted hF u).mono (F.le u) le_rfl
  let m := Filtration.natural B (fun u ↦ (hBm u).stronglyMeasurable) s
  have hm : F s ≤ @aePast Ω mΩ m P := by
    rw [hF s]
    refine sup_le (fun u hu ↦ ⟨u, hu, ae_of_all _ fun _ ↦ Iff.rfl⟩) ?_
    apply MeasurableSpace.generateFrom_le
    intro u hu
    exact ⟨∅, MeasurableSet.empty, ae_eq_empty.mpr hu.2⟩
  have hi := hB.indep_natural hBm s t hst
  refine (indep_iff_forall_indepSet P).2 fun U V hU hV ↦ ?_
  obtain ⟨W, hW, he⟩ := hm V hV
  have hUm : MeasurableSet[mΩ] U :=
    ((hBm t).sub (hBm s)).comap_le U hU
  refine (indepSet_iff_measure_inter_eq_mul hUm (F.le s V hV) (μ := P)).2 ?_
  have hinter : U ∩ V =ᵐ[P] U ∩ W := by
    filter_upwards [he] with ω hω
    simp only [Set.mem_inter_iff, hω]
  rw [measure_congr hinter, measure_congr he]
  exact (hi.indepSet_of_measurableSet hU hW).measure_inter_eq_mul

omit [MeasurableSpace Ω] in
private lemma continuous_generator {g : ℝ≥0 → Ω → ℝ → ℝ → ℝ} {K : ℝ}
    (hl : ∀ t ω y y' z z', |g t ω y z - g t ω y' z'| ≤ K * (|y - y'| + |z - z'|))
    (t : ℝ≥0) (ω : Ω) : Continuous (fun yz : ℝ × ℝ ↦ g t ω yz.1 yz.2) := by
  have hlip : LipschitzWith (2 * K.toNNReal) (fun yz : ℝ × ℝ ↦ g t ω yz.1 yz.2) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Prod.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat]
    have hK : K ≤ (K.toNNReal : ℝ) := Real.le_coe_toNNReal K
    have h := hl t ω x.1 y.1 x.2 y.2
    refine h.trans ((mul_le_mul_of_nonneg_right hK (by positivity)).trans ?_)
    rw [Real.dist_eq, Real.dist_eq]
    nlinarith [mul_le_mul_of_nonneg_left
      (le_max_left |x.1 - y.1| |x.2 - y.2|) K.toNNReal.coe_nonneg,
      mul_le_mul_of_nonneg_left (le_max_right |x.1 - y.1| |x.2 - y.2|) K.toNNReal.coe_nonneg]
  exact hlip.continuous

private lemma progressive_generator {g : ℝ≥0 → Ω → ℝ → ℝ → ℝ}
    (hg : ∀ y z, IsProgressive F fun t ω ↦ g t ω y z)
    (hc : ∀ t ω, Continuous (fun yz : ℝ × ℝ ↦ g t ω yz.1 yz.2))
    {Y Z : ℝ≥0 → Ω → ℝ} (hY : IsProgressive F Y) (hZ : IsProgressive F Z) :
    IsProgressive F (fun t ω ↦ g t ω (Y t ω) (Z t ω)) := by
  intro t
  let instPastMeasurableSpace : MeasurableSpace Ω := F t
  let U (yz : ℝ × ℝ) (x : Iic t × Ω) := g x.1 x.2 yz.1 yz.2
  have hm : Measurable (Function.uncurry U) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x ↦ hc x.1 x.2) (fun yz ↦ hg yz.1 yz.2 t)
  exact hm.comp (((hY t).prodMk (hZ t)).prodMk measurable_id)

private lemma ae_generator_order {g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ → ℝ}
    (hc₁ : ∀ t ω, Continuous (fun yz : ℝ × ℝ ↦ g₁ t ω yz.1 yz.2))
    (hc₂ : ∀ t ω, Continuous (fun yz : ℝ × ℝ ↦ g₂ t ω yz.1 yz.2))
    (hg : ∀ t y z, ∀ᵐ ω ∂P, g₂ t ω y z ≤ g₁ t ω y z) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ y z, g₂ t ω y z ≤ g₁ t ω y z := by
  have h : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ, g₂ t ω q.1 q.2 ≤ g₁ t ω q.1 q.2 :=
    ae_all_iff.2 fun q ↦ hg t q.1 q.2
  filter_upwards [h] with ω hω y z
  have hd : DenseRange (fun q : ℚ × ℚ ↦ ((q.1 : ℝ), (q.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact closure_minimal (range_subset_iff.2 hω) (isClosed_le (hc₂ t ω) (hc₁ t ω))
    (hd (y, z))

private noncomputable abbrev timeMeasure (T : ℝ≥0) : Measure ℝ :=
  volume.restrict (Ioc 0 (T : ℝ))

private abbrev readProcess (H : ℝ≥0 → Ω → ℝ) (p : Ω × ℝ) : ℝ :=
  H p.2.toNNReal p.1

private lemma measurable_readProcess {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H) :
    Measurable (readProcess H) :=
  (IsProgressive.measurable_toNNReal hH).comp measurable_swap

private lemma memLp_readProcess {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H) (T : ℝ≥0)
    (h₂ : ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) T, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) :
    MemLp (readProcess H) 2 (P.prod (timeMeasure T)) := by
  have hm := (measurable_readProcess hH).aestronglyMeasurable (μ := P.prod (timeMeasure T))
  rw [memLp_iff]
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := (2 : ℝ≥0∞))
    two_ne_zero ENNReal.ofNat_ne_top hm).2
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [lintegral_prod _ ((measurable_readProcess hH).eNorm.pow_const 2).aemeasurable]
  exact h₂.lt_top

private lemma memLp_generator [IsProbabilityMeasure P]
    {g : ℝ≥0 → Ω → ℝ → ℝ → ℝ} {Y Z : ℝ≥0 → Ω → ℝ} {K : ℝ} {T : ℝ≥0}
    (hl : ∀ t ω y y' z z', |g t ω y z - g t ω y' z'| ≤ K * (|y - y'| + |z - z'|))
    (hg : ∀ y z, IsProgressive F fun t ω ↦ g t ω y z)
    (hY : IsProgressive F Y) (hZ : IsProgressive F Z)
    (hg₂ : MemLp (readProcess fun t ω ↦ g t ω 0 0) 2 (P.prod (timeMeasure T)))
    (hY₂ : MemLp (readProcess Y) 2 (P.prod (timeMeasure T)))
    (hZ₂ : MemLp (readProcess Z) 2 (P.prod (timeMeasure T))) :
    MemLp (readProcess fun t ω ↦ g t ω (Y t ω) (Z t ω)) 2 (P.prod (timeMeasure T)) := by
  have hm := measurable_readProcess (progressive_generator hg (continuous_generator hl) hY hZ)
  have hb := hg₂.norm.add ((hY₂.norm.add hZ₂.norm).const_mul K)
  apply hb.mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun p ↦ by
    simp only [Real.norm_eq_abs, readProcess, Pi.add_apply]
    have h := hl p.2.toNNReal p.1 (Y p.2.toNNReal p.1) 0 (Z p.2.toNNReal p.1) 0
    simp only [sub_zero] at h
    linarith [abs_sub_abs_le_abs_sub
      (g p.2.toNNReal p.1 (Y p.2.toNNReal p.1) (Z p.2.toNNReal p.1)) (g p.2.toNNReal p.1 0 0)]

private lemma ae_drift_bound [IsProbabilityMeasure P]
    {g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ → ℝ} {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → ℝ} {K : ℝ} {T : ℝ≥0}
    (hl₁ : ∀ t ω y y' z z', |g₁ t ω y z - g₁ t ω y' z'| ≤ K * (|y - y'| + |z - z'|))
    (hl₂ : ∀ t ω y y' z z', |g₂ t ω y z - g₂ t ω y' z'| ≤ K * (|y - y'| + |z - z'|))
    (hg₁ : ∀ y z, IsProgressive F fun t ω ↦ g₁ t ω y z)
    (hg₂ : ∀ y z, IsProgressive F fun t ω ↦ g₂ t ω y z)
    (hg : ∀ t y z, ∀ᵐ ω ∂P, g₂ t ω y z ≤ g₁ t ω y z)
    (hY₁ : IsProgressive F Y₁) (hZ₁ : IsProgressive F Z₁)
    (hY₂ : IsProgressive F Y₂) (hZ₂ : IsProgressive F Z₂) :
    ∀ᵐ p ∂(P.prod (timeMeasure T)),
      readProcess (fun t ω ↦ g₂ t ω (Y₂ t ω) (Z₂ t ω) - g₁ t ω (Y₁ t ω) (Z₁ t ω)) p ≤
        K * (|readProcess (Y₂ - Y₁) p| + |readProcess (Z₂ - Z₁) p|) := by
  have hc₁ := continuous_generator hl₁
  have hc₂ := continuous_generator hl₂
  have hm₁ := measurable_readProcess (progressive_generator hg₁ hc₁ hY₁ hZ₁)
  have hm₂ := measurable_readProcess (progressive_generator hg₂ hc₂ hY₂ hZ₂)
  have hX := measurable_readProcess (hY₂.sub hY₁)
  have hZ := measurable_readProcess (hZ₂.sub hZ₁)
  have hmeas := measurableSet_le (hm₂.sub hm₁) ((measurable_const (a := K)).mul
    ((continuous_abs.measurable.comp hX).add (continuous_abs.measurable.comp hZ)))
  refine (Measure.ae_prod_iff_ae_ae hmeas).2 ((Measure.ae_ae_comm hmeas).2 ?_)
  exact ae_of_all _ fun t ↦ (ae_generator_order hc₁ hc₂ hg t.toNNReal).mono fun ω ho ↦ by
    dsimp [readProcess]
    calc
      _ ≤ g₂ t.toNNReal ω (Y₂ t.toNNReal ω) (Z₂ t.toNNReal ω) -
          g₂ t.toNNReal ω (Y₁ t.toNNReal ω) (Z₁ t.toNNReal ω) :=
        sub_le_sub_left (ho _ _) _
      _ ≤ _ := (le_abs_self _).trans (hl₂ _ _ _ _ _ _)

/-! ## The Itô isometry on events in the past -/

private noncomputable def clipElementary (H : ElementaryIntegrand F) (s : ℝ≥0)
    {S : Set Ω} (hS : MeasurableSet[F s] S) : ElementaryIntegrand F where
  n := H.n
  time := fun i ↦ max (H.time i) s
  monotone_time := fun _ _ h ↦ max_le_max_right _ (H.monotone_time h)
  coeff := fun i ↦ S.indicator (H.coeff i)
  measurable_coeff := fun i ↦
    ((H.measurable_coeff i).mono (F.mono (le_max_left _ _)) le_rfl).indicator
      (F.mono (le_max_right _ _) S hS)
  bound := max 0 H.bound
  abs_coeff_le := fun i ω ↦ by
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      exact (H.abs_coeff_le i ω).trans (le_max_right _ _)
    · simp [indicator_of_notMem hω]

private lemma clipElementary_toProcess (H : ElementaryIntegrand F) (s : ℝ≥0)
    {S : Set Ω} (hS : MeasurableSet[F s] S) (u : ℝ≥0) (ω : Ω) :
    (clipElementary H s hS).toProcess u ω =
      (Ioi s).indicator (fun _ ↦ S.indicator (H.toProcess u) ω) u := by
  classical
  unfold ElementaryIntegrand.toProcess
  by_cases hs : s < u
  · simp only [mem_Ioi.mpr hs, indicator_of_mem, clipElementary]
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      apply Finset.sum_congr rfl
      intro i _
      simp only [indicator, mem_Ioc, max_lt_iff, hs, and_true, le_max_iff, not_le.mpr hs, or_false,
        hω, ite_true]
    · simp [indicator_of_notMem hω]
  · rw [indicator_of_notMem (fun hu ↦ hs hu)]
    refine Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun hi ↦ ?_) _
    exact hs ((le_max_right _ _).trans_lt hi.1)

private lemma clipElementary_itoIntegral (H : ElementaryIntegrand F)
    {s t : ℝ≥0} (hst : s ≤ t) {S : Set Ω} (hS : MeasurableSet[F s] S) (ω : Ω) :
    (clipElementary H s hS).itoIntegral B t ω =
      S.indicator (fun x ↦ H.itoIntegral B t x - H.itoIntegral B s x) ω := by
  classical
  simp only [ElementaryIntegrand.itoIntegral, clipElementary]
  by_cases hω : ω ∈ S
  · rw [indicator_of_mem hω, ← Finset.sum_sub_distrib]
    simp only [indicator_of_mem hω]
    apply Finset.sum_congr rfl
    intro i _
    have he (a : ℝ≥0) :
        B (min (max a s) t) ω = B (min a t) ω - B (min a s) ω + B s ω := by
      rcases le_total a s with h | h
      · simp [max_eq_right h, min_eq_left h, min_eq_left (h.trans hst), min_eq_left hst]
      · simp [max_eq_left h, min_eq_right h]
    rw [he, he]
    ring
  · simp [indicator_of_notMem hω]

private lemma square_tendsto_measure {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (hν : ν ≤ μ) {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n ↦ ∫ x, f n x ^ 2 ∂ν) atTop (𝓝 (∫ x, g x ^ 2 ∂ν)) := by
  have hmem (f : α → ℝ) (hf : MemLp f 2 μ) : MemLp f 2 ν := hf.mono_measure hν
  let R (x : Lp ℝ 2 μ) : Lp ℝ 2 ν := (hmem x (Lp.memLp x)).toLp x
  have hR : LipschitzWith 1 R := by
    intro x y
    simp only [R, Lp.edist_toLp_toLp, ENNReal.coe_one, one_mul]
    rw [Lp.edist_def]
    exact eLpNorm_mono_measure _ hν
  have he (f : α → ℝ) (hf : MemLp f 2 μ) :
      ‖R (hf.toLp f)‖ ^ 2 = ∫ x, f x ^ 2 ∂ν := by
    have hh : R (hf.toLp f) = (hmem f hf).toLp f := by
      refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
      have he : (hf.toLp f : α → ℝ) =ᵐ[ν] f := ae_mono hν hf.coeFn_toLp
      exact he.trans (hmem f hf).coeFn_toLp.symm
    rw [hh, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem f hf).coeFn_toLp] with x hx
    simp [hx, pow_two]
  simpa only [Function.comp_apply, he] using ((hR.continuous.tendsto _).comp h).norm.pow 2

/-! ## Continuous adapted modifications -/

private lemma null_in_augmented (hF : IsAugmentedBrownianFiltration P F B) (t : ℝ≥0)
    {S : Set Ω} (hS : MeasurableSet S) (h₀ : P S = 0) : MeasurableSet[F t] S := by
  rw [hF t]
  exact (le_sup_right : MeasurableSpace.generateFrom _ ≤ _ ⊔ _) S
    (MeasurableSpace.measurableSet_generateFrom ⟨hS, h₀⟩)

private lemma measurable_augmented_of_ae (hF : IsAugmentedBrownianFiltration P F B) (t : ℝ≥0)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable[F t] g) (he : f =ᵐ[P] g) :
    Measurable[F t] f := by
  intro S hS
  let N := {ω | f ω ≠ g ω}
  have hN : MeasurableSet N := (measurableSet_eq_fun hf (hg.mono (F.le t) le_rfl)).compl
  have hN₀ : P N = 0 := ae_iff.1 he
  have heq : f ⁻¹' S = (g ⁻¹' S \ N) ∪ (f ⁻¹' S ∩ N) := by
    ext ω
    by_cases h : ω ∈ N
    · simp [h]
    · have hh : f ω = g ω := by simpa [N] using h
      simp [h, hh]
  rw [heq]
  exact ((hg hS).diff (null_in_augmented hF t hN hN₀)).union
    (null_in_augmented hF t ((hf hS).inter hN) (measure_mono_null inter_subset_right hN₀))

private lemma adapted_continuous_version (hF : IsAugmentedBrownianFiltration P F B)
    {I J : ℝ≥0 → Ω → ℝ} (hI : Adapted F I)
    (hc : ∀ ω, Continuous (J · ω)) (he : ∀ t, J t =ᵐ[P] I t) :
    ∃ M : ℝ≥0 → Ω → ℝ, Adapted F M ∧ (∀ ω, Continuous (M · ω)) ∧
      ∀ t, M t =ᵐ[P] I t := by
  classical
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  obtain ⟨N, hN, hmN, hN₀⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (ae_all_iff.2 (fun n ↦ he (d n))))
  let M (t : ℝ≥0) : Ω → ℝ := Nᶜ.indicator (J t)
  have hcM (ω : Ω) : Continuous (M · ω) := by
    by_cases hw : ω ∈ N
    · simpa [M, hw] using (continuous_const (y := (0 : ℝ)))
    · simpa [M, hw] using hc ω
  have heM (t : ℝ≥0) : M t =ᵐ[P] I t := by
    have hNae : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa using hN₀
    filter_upwards [hNae, he t] with ω hw hω
    simpa [M, hw] using hω
  have hdM (n : ℕ) : M (d n) = Nᶜ.indicator (I (d n)) := by
    ext ω
    by_cases hw : ω ∈ N
    · simp [M, hw]
    have hh : ∀ j, J (d j) ω = I (d j) ω := by
      by_contra hn
      exact hw (hN (Set.mem_ofPred_eq.mpr hn))
    simp [M, hw, hh]
  refine ⟨M, fun t ↦ measurable_augmented_of_ae hF t ?_ (hI t) (heM t), hcM, heM⟩
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 (hd t)
  choose v hv using hu
  refine measurable_of_tendsto_metrizable (f := fun n ↦ M (d (v n))) (fun n ↦ ?_) ?_
  · rw [hdM]
    exact ((hI _).mono (F.le _) le_rfl).indicator hmN.compl
  · refine tendsto_pi_nhds.2 fun ω ↦ (hcM ω).continuousAt.tendsto.comp ?_
    simpa only [hv] using hut

/-! ## The square of the martingale minus its integrated variance -/

private lemma elementary_memLp_process [IsProbabilityMeasure P]
    (H : ElementaryIntegrand F) (T : ℝ≥0) :
    MemLp (readProcess H.toProcess) 2 (P.prod (timeMeasure T)) := by
  exact MemLp.of_bound (H.measurable_toProcess.comp measurable_swap).aestronglyMeasurable
    (H.n * H.bound) (ae_of_all _ fun p ↦ by
      simpa [readProcess, Real.norm_eq_abs] using (H.abs_toProcess_le p.2.toNNReal p.1))

private lemma elementary_restricted_isometry
    (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    (H : ElementaryIntegrand F) {s t : ℝ≥0} (hst : s ≤ t)
    {S : Set Ω} (hS : MeasurableSet[F s] S) :
    (∫ ω in S, (H.itoIntegral B t ω - H.itoIntegral B s ω) ^ 2 ∂P) =
      ∫ p, readProcess H.toProcess p ^ 2
        ∂((P.restrict S).prod (volume.restrict (Ioc (s : ℝ) t))) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hSm := F.le s S hS
  let H' := clipElementary H s hS
  have htime : volume.restrict (Ioc (s : ℝ) t) ≤ timeMeasure t :=
    Measure.restrict_mono (Ioc_subset_Ioc_left s.coe_nonneg) le_rfl
  have hp := ((elementary_memLp_process (P := P) H t).mono_measure
    (Measure.prod_mono (Measure.restrict_le_self (s := S)) htime)).integrable_sq
  calc
    _ = ∫ ω, H'.itoIntegral B t ω ^ 2 ∂P := by
      rw [← integral_indicator hSm]
      congr 1
      funext ω
      rw [clipElementary_itoIntegral H hst hS]
      by_cases hω : ω ∈ S <;> simp [hω]
    _ = ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), H'.toProcess u.toNNReal ω ^ 2) ∂P :=
      H'.integral_itoIntegral_sq hB hBF hInd t
    _ = _ := by
      rw [integral_prod _ hp, ← integral_indicator hSm]
      congr 1
      funext ω
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      by_cases hω : ω ∈ S
      · rw [indicator_of_mem hω]
        have he (u : ℝ) :
            H'.toProcess u.toNNReal ω ^ 2 =
              (Ioi (s : ℝ)).indicator (fun u ↦ H.toProcess u.toNNReal ω ^ 2) u := by
          rw [clipElementary_toProcess H s hS]
          have hiff : s < u.toNNReal ↔ (s : ℝ) < u := by
            exact Real.lt_toNNReal_iff_coe_lt
          by_cases h : (s : ℝ) < u
          · simp [h, hiff.mpr h, hω]
          · have hn : ¬ s < u.toNNReal := mt hiff.mp h
            simp [h, hn, hω]
        simp_rw [he]
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
        congr 2
        ext u
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨hu, _, ht⟩ ↦ ⟨hu, ht⟩, fun ⟨hu, ht⟩ ↦ ⟨hu, s.coe_nonneg.trans_lt hu, ht⟩⟩
      · rw [indicator_of_notMem hω]
        simp [H', clipElementary_toProcess, hω]

private lemma restricted_isometry [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H) {s t : ℝ≥0} (hst : s ≤ t)
    (h₂ : ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    {S : Set Ω} (hS : MeasurableSet[F s] S) :
    (∫ ω in S, (itoIntegral P F B H t ω - itoIntegral P F B H s ω) ^ 2 ∂P) =
      ∫ p, readProcess H p ^ 2 ∂((P.restrict S).prod (volume.restrict (Ioc (s : ℝ) t))) := by
  obtain ⟨hm, K, hK⟩ := isItoApproximable_of_isProgressive hH t h₂
  have hKs : Tendsto (fun n ↦ integrandDist P (K n).toProcess H s) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK (fun _ ↦ bot_le)
      (fun _ ↦ lintegral_mono fun _ ↦
        lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hst)))
  have hlt := tendsto_toL2_itoIntegral hB hBF hInd hm hK
  have hls := tendsto_toL2_itoIntegral hB hBF hInd
    (measurable_restrictIoc (IsProgressive.measurable_toNNReal hH) s) hKs
  have hnorm (r : ℝ≥0) (n : ℕ) :
      toL2 P ((K n).itoIntegral B r) =
        ((K n).memLp_itoIntegral hB r).toLp ((K n).itoIntegral B r) := by
    simp [toL2, (K n).memLp_itoIntegral hB r]
  have hval (r : ℝ≥0) :
      itoIntegralL2 P F B H r = (memLp_itoIntegral P F B H r).toLp (itoIntegral P F B H r) :=
    Lp.ext ((itoIntegral_ae_eq P F B H r).symm.trans
      (memLp_itoIntegral P F B H r).coeFn_toLp.symm)
  have hleft := hlt.sub hls
  simp_rw [hnorm, hval, ← MemLp.toLp_sub] at hleft
  have hstR : (s : ℝ) ≤ t := by exact_mod_cast hst
  have htime : volume.restrict (Ioc (s : ℝ) t) ≤ timeMeasure t :=
    Measure.restrict_mono (Ioc_subset_Ioc_left s.coe_nonneg) le_rfl
  have hl := square_tendsto_measure (Measure.restrict_le_self (μ := P) (s := S))
    (fun n ↦ ((K n).memLp_itoIntegral hB t).sub ((K n).memLp_itoIntegral hB s))
    ((memLp_itoIntegral P F B H t).sub (memLp_itoIntegral P F B H s)) hleft
  have hH₂ := memLp_readProcess hH t h₂
  have hKn (n : ℕ) := elementary_memLp_process (P := P) (K n) t
  have he (n : ℕ) :
      integrandDist P (K n).toProcess H t =
        edist ((hKn n).toLp (readProcess (K n).toProcess)) (hH₂.toLp (readProcess H)) ^ 2 := by
    rw [Lp.edist_toLp_toLp, integrandDist_eq_eLpNorm_sq
      (measurable_restrictIoc (K n).measurable_toProcess t) hm]
    rfl
  have helim : Tendsto (fun n ↦ edist ((hKn n).toLp (readProcess (K n).toProcess))
      (hH₂.toLp (readProcess H))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ≥0∞ ↦ x ^ ((2 : ℝ)⁻¹)) (𝓝 0)
        (𝓝 ((0 : ℝ≥0∞) ^ ((2 : ℝ)⁻¹))) := ENNReal.continuous_rpow_const.continuousAt
    have h' := hlim.comp hK
    rw [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)] at h'
    refine h'.congr fun n ↦ ?_
    simp only [Function.comp_apply, he]
    exact ENNReal.pow_rpow_inv_natCast (n := 2) two_ne_zero _
  have hright := square_tendsto_measure
    (Measure.prod_mono (Measure.restrict_le_self (μ := P) (s := S)) htime)
      hKn hH₂ (tendsto_iff_edist_tendsto_0.2 helim)
  apply tendsto_nhds_unique hl
  refine hright.congr fun n ↦ ?_
  exact (elementary_restricted_isometry hB hBF hInd (K n) hst hS).symm

private lemma integral_mul_condExp [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f g j : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hg : Integrable g P) (hfg : Integrable (fun ω ↦ f ω * g ω) P)
    (he : P[g | m] =ᵐ[P] j) :
    (∫ ω, f ω * g ω ∂P) = ∫ ω, f ω * j ω ∂P := by
  rw [← integral_condExp hm]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hfg hg, he] with ω h₁ h₂
  exact h₁.trans (congrArg (f ω * ·) h₂)

private lemma martingale_bracket [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H)
    (h₂ : ∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) :
    Martingale (fun t ω ↦ itoIntegral P F B H t ω ^ 2 -
      ∫ u in (0 : ℝ)..t, H u.toNNReal ω ^ 2) F P := by
  let J := itoIntegral P F B H
  let A (t : ℝ≥0) (ω : Ω) := ∫ u in (0 : ℝ)..t, H u.toNNReal ω ^ 2
  have hJ : Martingale J F P := martingale_itoIntegral_of_isProgressive hB hBF hInd hH h₂
  have hJ₂ (t : ℝ≥0) : MemLp (J t) 2 P := memLp_itoIntegral P F B H t
  have hA : Adapted F A :=
    IsProgressive.adapted_timeIntegral (H := fun t ω ↦ H t ω ^ 2)
      (fun t ↦ (hH t).pow_const 2)
  have hA₁ (t : ℝ≥0) : Integrable (A t) P := by
    simpa only [A, intervalIntegral.integral_of_le t.coe_nonneg] using
      (memLp_readProcess hH t (h₂ t)).integrable_sq.integral_prod_left
  let Q (t : ℝ≥0) (ω : Ω) := J t ω ^ 2 - A t ω
  have hQ₁ (t : ℝ≥0) : Integrable (Q t) P := (hJ₂ t).integrable_sq.sub (hA₁ t)
  have hQm (t : ℝ≥0) : StronglyMeasurable[F t] (Q t) :=
    (((hJ.stronglyMeasurable t).measurable.pow_const 2).sub (hA t)).stronglyMeasurable
  change Martingale Q F P
  refine ⟨hQm, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hQ₁ t)
    (fun _ _ _ ↦ (hQ₁ s).integrableOn) (fun S hS _ ↦ ?_)
    (hQm s).aestronglyMeasurable).symm⟩
  have hSm := F.le s S hS
  have hstR : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hmono : volume.restrict (Ioc (s : ℝ) t) ≤ timeMeasure t :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_left s.coe_nonneg)
  have hp := ((memLp_readProcess hH t (h₂ t)).mono_measure
    (Measure.prod_mono (Measure.restrict_le_self (s := S)) hmono)).integrable_sq
  have hcross (r : ℝ≥0) (hr : s ≤ r) :
      ∫ ω in S, J s ω * J r ω ∂P = ∫ ω in S, J s ω ^ 2 ∂P := by
    rw [← integral_indicator hSm, ← integral_indicator hSm]
    have hm := (hJ.stronglyMeasurable s).indicator hS
    have hi := ((hJ₂ s).indicator hSm.nullMeasurableSet).integrable_mul (hJ₂ r)
    convert integral_mul_condExp (F.le s) hm (hJ.integrable r) hi (hJ.condExp_ae_eq hr)
      using 1 <;> apply integral_congr_ae <;> apply ae_of_all P <;> intro ω <;>
      by_cases h : ω ∈ S <;> simp [h, pow_two]
  have hsquares :
      (∫ ω in S, J t ω ^ 2 ∂P) - ∫ ω in S, J s ω ^ 2 ∂P =
        ∫ ω in S, (J t ω - J s ω) ^ 2 ∂P := by
    have hai : Integrable (fun ω ↦ J t ω ^ 2) (P.restrict S) :=
      (hJ₂ t).integrable_sq.integrableOn
    have hbi : Integrable (fun ω ↦ J s ω * J t ω) (P.restrict S) :=
      ((hJ₂ s).integrable_mul (hJ₂ t)).integrableOn
    have hci : Integrable (fun ω ↦ J s ω ^ 2) (P.restrict S) :=
      (hJ₂ s).integrable_sq.integrableOn
    symm
    calc
      _ = ∫ ω in S, (J t ω ^ 2 - 2 * (J s ω * J t ω)) + J s ω ^ 2 ∂P := by
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      _ = _ := by
        have had : Integrable (fun ω ↦ J t ω ^ 2 - 2 * (J s ω * J t ω)) (P.restrict S) :=
          hai.sub (hbi.const_mul 2)
        rw [integral_add had hci, integral_sub hai (hbi.const_mul 2),
          integral_const_mul, hcross t hst]
        ring
  have htime :
      (∫ ω in S, A t ω ∂P) - ∫ ω in S, A s ω ∂P =
        ∫ p, readProcess H p ^ 2 ∂((P.restrict S).prod (volume.restrict (Ioc (s : ℝ) t))) := by
    rw [← integral_sub (hA₁ t).integrableOn (hA₁ s).integrableOn, integral_prod _ hp]
    refine integral_congr_ae (ae_mono Measure.restrict_le_self ?_)
    filter_upwards [(memLp_readProcess hH t (h₂ t)).integrable_sq.prod_right_ae] with ω hω
    have hi : IntervalIntegrable (fun u ↦ H u.toNNReal ω ^ 2) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).2 hω
    simp only [A]
    rw [intervalIntegral.integral_interval_sub_left hi
      (hi.mono_set (by rw [uIcc_of_le s.coe_nonneg, uIcc_of_le t.coe_nonneg]
                       exact Icc_subset_Icc_right hstR)),
      intervalIntegral.integral_of_le hstR]
  have he := restricted_isometry hB hBF hInd hH hst (h₂ t) hS
  simp only [Q, integral_sub (hJ₂ _).integrable_sq.integrableOn (hA₁ _).integrableOn]
  change (∫ ω in S, J s ω ^ 2 ∂P) - (∫ ω in S, A s ω ∂P) =
    (∫ ω in S, J t ω ^ 2 ∂P) - (∫ ω in S, A t ω ∂P)
  linarith [hsquares, htime, he]

/-! ## Conditional expectations at bounded stopping times -/

private lemma stopped_eq_condExp_terminal [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (hc : ∀ ω, Continuous (M · ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) {t : ℝ≥0}
    (hτt : ∀ ω, τ ω ≤ t) :
    (fun ω ↦ M (τ ω) ω) =ᵐ[P] P[M t | hτ.measurableSpace] := by
  have he := Martingale.stoppedValue_ae_eq_condExp_of_le_of_continuous
    hM hc hτ (isStoppingTime_const F t) (fun ω ↦ WithTop.coe_le_coe.mpr (hτt ω))
    (n := t) (fun _ ↦ le_rfl)
  have hpoint : stoppedValue M (fun ω ↦ (τ ω : WithTop ℝ≥0)) = fun ω ↦ M (τ ω) ω := by
    ext ω
    change M (WithTop.untopA (↑(τ ω))) ω = M (τ ω) ω
    rfl
  rwa [hpoint, stoppedValue_const] at he

private lemma stopped_condExp [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (hc : ∀ ω, Continuous (M · ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) {r t : ℝ≥0}
    (hτt : ∀ ω, τ ω ≤ t) (hr : r ≤ t) :
    P[(fun ω ↦ M (τ ω) ω) | F r] =ᵐ[P] (fun ω ↦ M (min r (τ ω)) ω) := by
  have ht := stopped_eq_condExp_terminal hM hc hτ hτt
  let σ (ω : Ω) := min r (τ ω)
  have hσ : IsStoppingTime F (fun ω ↦ (σ ω : WithTop ℝ≥0)) := by
    simpa only [σ, WithTop.coe_min, min_comm] using hτ.min_const r
  have hme := hσ.measurableSpace_mono hτ (fun ω ↦ WithTop.coe_le_coe.mpr (min_le_right r (τ ω)))
  have hmr : hσ.measurableSpace ≤ F r :=
    (hσ.measurableSpace_mono (isStoppingTime_const F r)
      (fun ω ↦ WithTop.coe_le_coe.mpr (min_le_left r (τ ω)))).trans
        (IsStoppingTime.measurableSpace_const F r).le
  have hs := stopped_eq_condExp_terminal hM hc hσ (fun ω ↦ (min_le_left r (τ ω)).trans hr)
  let U (ω : Ω) := M (τ ω) ω
  let V (ω : Ω) := M (σ ω) ω
  have hU : Integrable U P := integrable_condExp.congr ht.symm
  have hV : Integrable V P := integrable_condExp.congr hs.symm
  have hVmeas : StronglyMeasurable[F r] V :=
    ((measurable_stoppedValue
      (hM.stronglyAdapted.isStronglyProgressive_of_continuous hc) hσ).stronglyMeasurable.mono hmr)
  have hpast : P[U | hσ.measurableSpace] =ᵐ[P] V :=
    (condExp_congr_ae ht).trans ((condExp_condExp_of_le hme hτ.measurableSpace_le).trans hs.symm)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le r) hU
    (fun _ _ _ ↦ hV.integrableOn) ?_ hVmeas.aestronglyMeasurable).symm
  intro S hSr _
  let A := S ∩ {ω | (r : WithTop ℝ≥0) ≤ τ ω}
  have hSm := F.le r S hSr
  have hAr : MeasurableSet[F r] A :=
    hSr.inter (hτ.measurableSet_ge r)
  have hA : MeasurableSet[hσ.measurableSpace] A := by
    refine (hσ.measurableSet A).2 ⟨le_iSup (fun u ↦ F u) r A hAr, fun k ↦ ?_⟩
    by_cases hk : k < r
    · have he : A ∩ {ω | (σ ω : WithTop ℝ≥0) ≤ k} = ∅ := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hτr⟩, hσk⟩
        have h₁ : r ≤ τ ω := WithTop.coe_le_coe.mp hτr
        have h₂ : min r (τ ω) ≤ k := WithTop.coe_le_coe.mp hσk
        exact hk.not_ge (min_eq_left h₁ ▸ h₂)
      rw [he]
      exact @MeasurableSet.empty _ (F k)
    · have hkr := le_of_not_gt hk
      have he : A ∩ {ω | (σ ω : WithTop ℝ≥0) ≤ k} = A := by
        ext ω
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, WithTop.coe_le_coe.mpr
          ((min_le_left r (τ ω)).trans hkr)⟩⟩
      rw [he]
      exact F.mono hkr A hAr
  have hAm := hσ.measurableSpace_le A hA
  have heqA : (∫ ω in A, V ω ∂P) = ∫ ω in A, U ω ∂P := by
    rw [← setIntegral_condExp hσ.measurableSpace_le hU hA]
    exact integral_congr_ae (ae_mono Measure.restrict_le_self hpast.symm)
  have heqB : (∫ ω in S \ A, V ω ∂P) = ∫ ω in S \ A, U ω ∂P := by
    refine setIntegral_congr_fun (hSm.diff hAm) fun ω hω ↦ ?_
    have hτr : τ ω ≤ r := le_of_not_ge fun hh ↦ hω.2 ⟨hω.1, WithTop.coe_le_coe.mpr hh⟩
    simp [U, V, σ, min_eq_right hτr]
  calc
    _ = (∫ ω in A, V ω ∂P) + ∫ ω in S \ A, V ω ∂P := by
      rw [← setIntegral_union disjoint_sdiff_self_right (hSm.diff hAm)
        hV.integrableOn hV.integrableOn, union_sdiff_cancel (inter_subset_left : A ⊆ S)]
    _ = (∫ ω in A, U ω ∂P) + ∫ ω in S \ A, U ω ∂P := by rw [heqA, heqB]
    _ = _ := by
      rw [← setIntegral_union disjoint_sdiff_self_right (hSm.diff hAm)
        hU.integrableOn hU.integrableOn, union_sdiff_cancel (inter_subset_left : A ⊆ S)]

/-! ## Energy identities for time integrals -/

private lemma square_primitive {f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : IntervalIntegrable f volume s t) :
    (∫ u in s..t, f u) ^ 2 =
      2 * ∫ u in s..t, f u * (∫ v in s..u, f v) := by
  let A (u : ℝ) := ∫ v in s..u, f v
  have ha := hf.absolutelyContinuousOnInterval_intervalIntegral (c := s) left_mem_uIcc
  have ha' : AbsolutelyContinuousOnInterval (fun u ↦ A u ^ 2) s t := by
    simpa only [pow_two] using ha.fun_mul ha
  have hFTC := ha'.integral_deriv_eq_sub
  have he : ∀ᵐ u, u ∈ Ioc s t → deriv (fun v ↦ A v ^ 2) u = 2 * (f u * A u) := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf] with u hu h
    have h₁ : u ∈ uIcc s t := by rw [uIcc_of_le hst]; exact Ioc_subset_Icc_self h
    have h₂ := (hu h₁ s left_mem_uIcc).pow 2
    norm_num at h₂
    have hh : HasDerivAt (fun v ↦ A v ^ 2) ((2 * A u) * f u) u := h₂
    rw [hh.deriv]
    ring
  rw [intervalIntegral.integral_of_le hst] at hFTC
  rw [show A s ^ 2 = 0 by simp [A], sub_zero] at hFTC
  change A t ^ 2 = _
  rw [← hFTC, intervalIntegral.integral_of_le hst, ← integral_const_mul]
  exact integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 he)

private lemma integral_terminal_mul_primitive [IsProbabilityMeasure P]
    {J d : ℝ≥0 → Ω → ℝ} {W : Ω → ℝ} {s t : ℝ≥0}
    (hd : ∀ r ∈ Ioc (s : ℝ) t, Measurable[F r.toNNReal] (d r.toNNReal)) (hW : MemLp W 2 P)
    (hJ : MemLp (readProcess J) 2 (P.prod (volume.restrict (Ioc (s : ℝ) t))))
    (hd₂ : MemLp (readProcess d) 2 (P.prod (volume.restrict (Ioc (s : ℝ) t))))
    (hst : s ≤ t)
    (he : ∀ r ∈ Ioc (s : ℝ) t, P[W | F r.toNNReal] =ᵐ[P] J r.toNNReal) :
    (∫ ω, W ω * (∫ r in (s : ℝ)..(t : ℝ), d r.toNNReal ω) ∂P) =
      ∫ p, readProcess J p * readProcess d p
        ∂(P.prod (volume.restrict (Ioc (s : ℝ) t))) := by
  let ν : Measure ℝ := volume.restrict (Ioc (s : ℝ) t)
  have I₁ := (hW.comp_fst ν).integrable_mul hd₂
  have I₂ := hJ.integrable_mul hd₂
  have hs : (s : ℝ) ≤ t := by exact_mod_cast hst
  change _ = ∫ p, (readProcess J * readProcess d) p ∂(P.prod ν)
  rw [integral_prod_symm _ I₂]
  simp only [intervalIntegral.integral_of_le hs, ← integral_const_mul]
  change (∫ ω, ∫ r, ((fun x : Ω × ℝ ↦ W x.1) * readProcess d) (ω, r) ∂ν ∂P) = _
  rw [← integral_prod _ I₁, integral_prod_symm _ I₁]
  apply integral_congr_ae
  have hmem : ∀ᵐ r ∂ν, r ∈ Ioc (s : ℝ) t := ae_restrict_mem measurableSet_Ioc
  filter_upwards [I₁.prod_left_ae, hmem] with r hr hrI
  have hm := (hd r hrI).stronglyMeasurable
  have hi : Integrable (d r.toNNReal * W) P := by
    change Integrable (fun x ↦ d r.toNNReal x * W x) P
    have heq : (fun x ↦ d r.toNNReal x * W x) =
        (fun x ↦ ((fun x : Ω × ℝ ↦ W x.1) * readProcess d) (x, r)) := by
      funext x
      exact mul_comm _ _
    rwa [heq]
  simpa [readProcess, mul_comm] using
    integral_mul_condExp (F.le r.toNNReal) hm (hW.integrable (by norm_num)) hi (he r hrI)

private lemma integral_primitive_sq [IsProbabilityMeasure P]
    {d : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hd₂ : MemLp (readProcess d) 2 (P.prod (volume.restrict (Ioc (s : ℝ) t))))
    (hA₂ : MemLp (readProcess (fun u ω ↦ ∫ v in (s : ℝ)..(u : ℝ), d v.toNNReal ω))
      2 (P.prod (volume.restrict (Ioc (s : ℝ) t)))) :
    (∫ ω, (∫ r in (s : ℝ)..(t : ℝ), d r.toNNReal ω) ^ 2 ∂P) =
      2 * ∫ p, readProcess d p * (∫ v in (s : ℝ)..p.2.toNNReal, d v.toNNReal p.1)
        ∂(P.prod (volume.restrict (Ioc (s : ℝ) t))) := by
  have hs : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hi := hd₂.integrable_mul hA₂
  change _ = 2 * ∫ p, (readProcess d *
    readProcess (fun u ω ↦ ∫ v in (s : ℝ)..(u : ℝ), d v.toNNReal ω)) p ∂_
  rw [integral_prod _ hi, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(hd₂.integrable (by norm_num)).prod_right_ae] with ω hω
  have ha := square_primitive hs ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 hω)
  rw [ha, intervalIntegral.integral_of_le hs]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  simp [readProcess, Real.coe_toNNReal _ (s.coe_nonneg.trans hu.1.le)]

private lemma integral_sq_sub [IsFiniteMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, (f ω - g ω) ^ 2 ∂P) =
      (∫ ω, f ω ^ 2 ∂P) - 2 * (∫ ω, f ω * g ω ∂P) + ∫ ω, g ω ^ 2 ∂P := by
  calc
    _ = ∫ ω, (f ω ^ 2 - 2 * (f ω * g ω)) + g ω ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    _ = _ := by
      have hi : Integrable (fun ω ↦ f ω ^ 2 - 2 * (f ω * g ω)) P :=
        hf.integrable_sq.sub ((hf.integrable_mul hg).const_mul 2)
      rw [integral_add hi hg.integrable_sq]
      have hib : Integrable (fun ω ↦ 2 * (f ω * g ω)) P := (hf.integrable_mul hg).const_mul 2
      rw [integral_sub hf.integrable_sq hib, integral_const_mul]

/-! ## Truncation and the first zero of a continuous process -/

private lemma memLp_to_energy [SFinite P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsProgressive F H) {t : ℝ≥0}
    (h₂ : MemLp (readProcess H) 2 (P.prod (timeMeasure t))) :
    ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
  have hm := measurable_readProcess hH
  have hn := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hm.aestronglyMeasurable).mp (memLp_iff.1 h₂)
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, readProcess,
    lintegral_prod _ ((hm.eNorm.pow_const 2).aemeasurable)] using hn.ne

private lemma progressive_cut {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H) (T : ℝ≥0) :
    IsProgressive F (restrictIoc H T) := by
  intro t
  exact (hH t).indicator (measurable_fst (measurable_subtype_coe measurableSet_Ioc))

private lemma energy_cut [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsProgressive F H) {T : ℝ≥0}
    (h₂ : MemLp (readProcess H) 2 (P.prod (timeMeasure T))) (t : ℝ≥0) :
    ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖restrictIoc H T u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
  apply ne_top_of_le_ne_top (memLp_to_energy hH h₂)
  apply lintegral_mono fun ω ↦ ?_
  have he : (fun u : ℝ ↦ ‖restrictIoc H T u.toNNReal ω‖ₑ ^ 2) =
      (Ioc (0 : ℝ) T).indicator (fun u ↦ ‖H u.toNNReal ω‖ₑ ^ 2) := by
    ext u
    have hk : u.toNNReal ∈ Ioc 0 T ↔ u ∈ Ioc (0 : ℝ) T :=
      and_congr Real.toNNReal_pos (Real.toNNReal_le_iff_le_coe)
    by_cases h : u ∈ Ioc (0 : ℝ) T <;>
      simp [restrictIoc, h, hk.mpr, hk.not.mpr]
  rw [he, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  exact lintegral_mono_set inter_subset_left

private lemma ito_cut_ae (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {H : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} (ht : t ≤ T) :
    itoIntegral P F B (restrictIoc H T) t =ᵐ[P] itoIntegral P F B H t := by
  have he := itoIntegralL2_congr hB hBF hInd
    (H := restrictIoc H T) (K := H) (t := t) fun u hu ω ↦ by
      simp [restrictIoc, show u ∈ Ioc 0 T from ⟨hu.1, hu.2.trans ht⟩]
  exact (itoIntegral_ae_eq P F B (restrictIoc H T) t).trans
    (he ▸ (itoIntegral_ae_eq P F B H t).symm)

private lemma continuous_primitive [IsProbabilityMeasure P]
    (hF : IsAugmentedBrownianFiltration P F B)
    {d : ℝ≥0 → Ω → ℝ} (hd : IsProgressive F d)
    (h₁ : ∀ (t : ℝ≥0), Integrable (readProcess d) (P.prod (timeMeasure t))) :
    ∃ D : ℝ≥0 → Ω → ℝ, Adapted F D ∧ (∀ ω, Continuous (D · ω)) ∧
      ∀ᵐ ω ∂P, (∀ t, D t ω = ∫ u in (0 : ℝ)..(t : ℝ), d u.toNNReal ω) ∧
        ∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ ↦ d u.toNNReal ω) volume 0 t := by
  let Good := {ω | ∀ n : ℕ, IntervalIntegrable
    (fun u : ℝ ↦ d u.toNNReal ω) volume 0 (n : ℝ)}
  have hae : ∀ᵐ ω ∂P, ω ∈ Good := by
    refine ae_all_iff.2 fun n ↦ ((h₁ (n : ℝ≥0)).prod_right_ae).mono fun ω hω ↦ ?_
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : 0 ≤ (n : ℝ))).2 hω
  obtain ⟨N, hNG, hN, hN₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  let D (t : ℝ≥0) : Ω → ℝ := Nᶜ.indicator (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), d u.toNNReal ω)
  have hall (ω : Ω) (hω : ω ∉ N) (t : ℝ≥0) :
      IntervalIntegrable (fun u : ℝ ↦ d u.toNNReal ω) volume 0 t := by
    have hg : ω ∈ Good := by by_contra hh; exact hω (hNG hh)
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    exact (hg n).mono_set (by
      rw [uIcc_of_le t.coe_nonneg, uIcc_of_le (Nat.cast_nonneg n)]
      exact Icc_subset_Icc_right hn.le)
  refine ⟨D, fun t ↦ (IsProgressive.adapted_timeIntegral hd t).indicator
    (null_in_augmented hF t hN hN₀).compl, fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ N
    · simpa [D, hω] using (continuous_const (y := (0 : ℝ)))
    have hn : Continuous (D · ω) := by
      refine continuous_iff_continuousAt.2 fun t ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt t
      have hi := hall ω hω (n : ℝ≥0)
      have hc := intervalIntegral.continuousOn_primitive_interval' (a := 0) hi left_mem_uIcc
      have hh : ContinuousOn (D · ω) (Iic (n : ℝ≥0)) := by
        have hsub : MapsTo ((↑) : ℝ≥0 → ℝ) (Iic (n : ℝ≥0)) (Icc 0 (n : ℝ)) :=
          fun u hu ↦ ⟨u.coe_nonneg, hu⟩
        have hn₀ : 0 ≤ (↑(n : ℝ≥0) : ℝ) := by positivity
        rw [uIcc_of_le hn₀] at hc
        simpa [D, hω, Function.comp_def] using hc.comp NNReal.continuous_coe.continuousOn hsub
      exact hh.continuousAt (Iic_mem_nhds hn)
    exact hn
  · have hn : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.2 (by simpa using hN₀)
    exact hn.mono fun ω hω ↦ ⟨fun t ↦ by simp [D, hω], hall ω hω⟩

private lemma first_zero {X : ℝ≥0 → Ω → ℝ} (ha : Adapted F X)
    (hc : ∀ ω, Continuous (X · ω)) {s T : ℝ≥0} (hsT : s ≤ T) :
    ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
      (∀ ω, τ ω ∈ Icc s T) ∧
      (∀ ω, 0 < X s ω → X T ω ≤ 0 → X (τ ω) ω = 0) ∧
      ∀ ω, 0 < X s ω → ∀ r ∈ Icc s (τ ω), 0 ≤ X r ω := by
  let C (ω : Ω) := {T} ∪ (Icc s T ∩ (X · ω) ⁻¹' {0})
  let τ (ω : Ω) := sInf (C ω)
  have hleast (ω : Ω) : IsLeast (C ω) (τ ω) :=
    (isCompact_singleton.union (isCompact_Icc.inter_right
      (isClosed_singleton.preimage (hc ω)))).isLeast_sInf ⟨T, Or.inl rfl⟩
  have hmem (ω : Ω) : τ ω ∈ Icc s T := by
    rcases (hleast ω).1 with he | he
    · simpa [mem_singleton_iff.mp he] using right_mem_Icc.2 hsT
    · exact he.1
  have hhits (ω : Ω) {r : ℝ≥0} (hr : r ∈ Icc s T) (hX : 0 ≤ X s ω) (hR : X r ω ≤ 0) :
      ∃ u ∈ C ω, u ≤ r ∧ X u ω = 0 := by
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hr.1 (hc ω).continuousOn
      (show 0 ∈ Icc (X r ω) (X s ω) from ⟨hR, hX⟩)
    exact ⟨u, Or.inr ⟨⟨hu.1, hu.2.trans hr.2⟩, he⟩, hu.2, he⟩
  refine ⟨τ, ?_, hmem, ?_, ?_⟩
  · intro t
    change MeasurableSet[F t] {ω | (τ ω : WithTop ℝ≥0) ≤ t}
    by_cases hts : t < s
    · suffices {ω | (τ ω : WithTop ℝ≥0) ≤ t} = ∅ by rw [this]; exact @MeasurableSet.empty _ (F t)
      ext ω
      exact iff_false_intro fun h ↦ hts.not_ge ((hmem ω).1.trans (WithTop.coe_le_coe.mp h))
    by_cases htT : T ≤ t
    · suffices {ω | (τ ω : WithTop ℝ≥0) ≤ t} = univ by rw [this]; exact @MeasurableSet.univ _ (F t)
      ext ω
      exact iff_true_intro (WithTop.coe_le_coe.mpr ((hmem ω).2.trans htT))
    have hh : {ω | (τ ω : WithTop ℝ≥0) ≤ t} = {ω | ∃ u ≤ t, X (max u s) ω = 0} := by
      ext ω
      change (τ ω : WithTop ℝ≥0) ≤ t ↔ _
      rw [WithTop.coe_le_coe]
      constructor
      · intro h
        rcases (hleast ω).1 with he | he
        · exact (htT ((mem_singleton_iff.mp he) ▸ h)).elim
        · exact ⟨τ ω, h, by simpa [max_eq_left (hmem ω).1] using he.2⟩
      · rintro ⟨u, hu, he⟩
        have hh := max_le hu (le_of_not_gt hts)
        exact ((hleast ω).2 (Or.inr ⟨⟨le_max_right _ _, hh.trans (le_of_lt (lt_of_not_ge htT))⟩,
          he⟩)).trans hh
    rw [hh]
    exact @measurableSet_exists_le_eq_of_continuous _ (fun u ↦ X (max u s)) (F t) 0 t
      (fun u hu ↦ (ha _).mono (F.mono (max_le hu (le_of_not_gt hts))) le_rfl)
      (fun ω ↦ (hc ω).comp (continuous_id.max continuous_const))
  · intro ω hp hn
    rcases (hleast ω).1 with he | he
    · obtain ⟨u, hu, huT, hz⟩ := hhits ω (right_mem_Icc.2 hsT) hp.le hn
      have hEq : τ ω = u := le_antisymm ((hleast ω).2 hu) ((mem_singleton_iff.mp he).symm ▸ huT)
      rwa [hEq]
    · exact he.2
  · intro ω hp r hr
    by_contra! hn
    obtain ⟨u, hu, hur, hz⟩ := hhits ω ⟨hr.1, hr.2.trans (hmem ω).2⟩ hp.le hn.le
    have hlt : u < r := lt_of_le_of_ne hur (fun he ↦ hn.ne (he ▸ hz))
    exact hlt.not_ge (hr.2.trans ((hleast ω).2 hu))

private lemma memLp_cut [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsProgressive F H) {T : ℝ≥0}
    (h₂ : MemLp (readProcess H) 2 (P.prod (timeMeasure T))) (t : ℝ≥0) :
    MemLp (readProcess (restrictIoc H T)) 2 (P.prod (timeMeasure t)) :=
  memLp_readProcess (progressive_cut hH T) t (energy_cut hH h₂ t)

/-! ## Moment bounds and the final-time integral inequality -/

private lemma integral_sq_bound {f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : MemLp f 2 (volume.restrict (Ioc s t))) :
    (∫ u in s..t, f u) ^ 2 ≤ (t - s) * ∫ u in Ioc s t, f u ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Ioc s t)
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := ν) (f := f) (g := fun _ ↦ (1 : ℝ))
    Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using (memLp_const (μ := ν) (p := 2) (1 : ℝ)))
  have hn (x : ℝ) : ‖x‖ ^ (2 : ℝ) = x ^ 2 := by
    rw [Real.rpow_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hν : ν univ = ENNReal.ofReal (t - s) := by simp [ν, Real.volume_Ioc]
  simp only [norm_one, mul_one, hn, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
    measureReal_def, hν, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at hh
  rw [intervalIntegral.integral_of_le hst]
  have h := (norm_integral_le_integral_norm (μ := ν) f).trans hh
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have he : 0 ≤ ∫ x, f x ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  change (∫ x, f x ∂ν) ^ 2 ≤ (t - s) * ∫ x, f x ^ 2 ∂ν
  calc
    _ = ‖∫ x, f x ∂ν‖ ^ 2 := by simp only [Real.norm_eq_abs, sq_abs]
    _ ≤ (Real.sqrt (∫ x, f x ^ 2 ∂ν) * Real.sqrt (t - s)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h
    _ = _ := by rw [mul_pow, Real.sq_sqrt he, Real.sq_sqrt (sub_nonneg.mpr hst), mul_comm]

private lemma memLp_primitive_at [IsProbabilityMeasure P] {d : ℝ≥0 → Ω → ℝ}
    (hd : IsProgressive F d) {t : ℝ≥0}
    (h₂ : MemLp (readProcess d) 2 (P.prod (timeMeasure t))) :
    MemLp (fun ω ↦ ∫ r in (0 : ℝ)..(t : ℝ), d r.toNNReal ω) 2 P := by
  have hm := (IsProgressive.adapted_timeIntegral hd t).mono (F.le t) le_rfl
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have hi := h₂.integrable_sq
  refine ((hi.integral_prod_left).const_mul (t : ℝ)).mono'
    (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hi.prod_right_ae] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hmω : Measurable (fun u : ℝ ↦ d u.toNNReal ω) :=
    (measurable_readProcess hd).comp (measurable_const.prodMk measurable_id)
  have hbound := integral_sq_bound t.coe_nonneg
    ((memLp_two_iff_integrable_sq hmω.aestronglyMeasurable).2 hω)
  rw [sub_zero] at hbound
  exact hbound

private lemma memLp_of_second_moments [IsProbabilityMeasure P] {U : ℝ≥0 → Ω → ℝ}
    {s t : ℝ≥0} (hm : Measurable (readProcess U)) {C : ℝ}
    (hC : ∀ r ∈ Ioc (s : ℝ) t, MemLp (U r.toNNReal) 2 P ∧
      (∫ ω, U r.toNNReal ω ^ 2 ∂P) ≤ C) :
    MemLp (readProcess U) 2 (P.prod (volume.restrict (Ioc (s : ℝ) t))) := by
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  let ν : Measure ℝ := volume.restrict (Ioc (s : ℝ) t)
  refine (integrable_prod_iff' (μ := P) (ν := ν) (hm.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr ↦
      (hC r hr).1.integrable_sq)
  · have hsm := ((hm.pow_const 2).norm).stronglyMeasurable.integral_prod_left' (μ := P)
    refine (integrable_const C).mono' hsm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr ↦ ?_)
    have hnonneg : 0 ≤ ∫ ω, U r.toNNReal ω ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simpa only [readProcess, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnonneg]
      using (hC r hr).2

private lemma reverse_gronwall {f : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hf : IntervalIntegrable f volume 0 T) (hn : ∀ x, 0 ≤ f x)
    (hbound : ∀ x ∈ Icc 0 T, f x ≤ K * ∫ r in x..T, f r) :
    ∀ x ∈ Icc 0 T, f x = 0 := by
  let G (x : ℝ) := ∫ r in x..T, f r
  have hGa : AbsolutelyContinuousOnInterval G 0 T := by
    have h := hf.absolutelyContinuousOnInterval_intervalIntegral (c := T) right_mem_uIcc
    convert h.neg using 1
    ext x
    exact intervalIntegral.integral_symm T x
  let E (x : ℝ) := Real.exp (K * x) * G x
  have hEa : AbsolutelyContinuousOnInterval E 0 T := by
    apply AbsolutelyContinuousOnInterval.fun_mul _ hGa
    have h : ContDiff ℝ 1 (fun x : ℝ ↦ Real.exp (K * x)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact h.contDiffOn.absolutelyContinuousOnInterval
  have hpos : ∀ᵐ r, r ∈ Icc 0 T → 0 ≤ deriv E r := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf] with r hr hm
    have hG : HasDerivAt G (- f r) r := by
      have hh := (hr (by simpa [uIcc_of_le hT] using hm) T right_mem_uIcc).neg
      convert hh using 1
      ext x
      exact intervalIntegral.integral_symm T x
    have hExp := (((hasDerivAt_id r).const_mul K).exp).mul hG
    have hh : HasDerivAt E (Real.exp (K * r) * (K * 1) * G r +
        Real.exp (K * r) * -f r) r := hExp
    rw [hh.deriv]
    have he := mul_nonneg (Real.exp_nonneg (K * r)) (sub_nonneg.mpr (hbound r hm))
    dsimp [G] at *
    linarith only [he]
  intro x hx
  have ha : AbsolutelyContinuousOnInterval E x T :=
    hEa.mono (by
      rw [uIcc_of_le hx.2, uIcc_of_le hT]
      exact Icc_subset_Icc_left hx.1)
  have he := ha.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hx.2] at he
  have hle : 0 ≤ E T - E x := by
    rw [← he]
    exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).2
      (hpos.mono fun r hr hI ↦ hr ⟨hx.1.trans hI.1.le, hI.2⟩))
  have hET : E T = 0 := by simp [E, G]
  have hGx : G x ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (Real.exp_pos (K * x))
    linarith only [hle, hET]
  exact le_antisymm ((hbound x hx).trans (mul_nonpos_of_nonneg_of_nonpos hK hGx)) (hn x)

/-! ## Energy before the first zero -/

private lemma integral_sq_add [IsFiniteMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, (f ω + g ω) ^ 2 ∂P) =
      (∫ ω, f ω ^ 2 ∂P) + 2 * (∫ ω, f ω * g ω ∂P) + ∫ ω, g ω ^ 2 ∂P := by
  have h := integral_sq_sub hf hg.neg
  simp only [Pi.neg_apply, sub_neg_eq_add, mul_neg, integral_neg, neg_sq] at h
  linarith only [h]

private lemma indicator_memLp [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P)
    {S : Set Ω} (hS : MeasurableSet S) : MemLp (S.indicator f) 2 P :=
  (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (hf.restrict S)

private lemma memLp_evaluate_stopped [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (hc : ∀ ω, Continuous (M · ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) {T : ℝ≥0}
    (hτT : ∀ ω, τ ω ≤ T) (h₂ : MemLp (M T) 2 P) :
    MemLp (fun ω ↦ M (τ ω) ω) 2 P :=
  (memLp_congr_ae (stopped_eq_condExp_terminal hM hc hτ hτT)).mpr (h₂.condExp (by norm_num))

private lemma integral_condExp_sq_le [IsProbabilityMeasure P] {f g : Ω → ℝ}
    {m : MeasurableSpace Ω} (hf : MemLp f 2 P) (he : P[f | m] =ᵐ[P] g) :
    (∫ ω, g ω ^ 2 ∂P) ≤ ∫ ω, f ω ^ 2 ∂P := by
  have hn (x : ℝ) : ‖x‖ ^ (2 : ℝ) = x ^ 2 := by
    rw [Real.rpow_two]
    simp [Real.norm_eq_abs, sq_abs]
  have h := integral_norm_condExp_rpow_le (m := m) (by norm_num : (1 : ℝ) ≤ 2)
    (show Integrable (fun ω ↦ ‖f ω‖ ^ (2 : ℝ)) P by simpa only [hn] using hf.integrable_sq)
  simp only [hn] at h
  have he₂ : (fun ω ↦ P[f | m] ω ^ 2) =ᵐ[P] (fun ω ↦ g ω ^ 2) :=
    he.mono fun ω hω ↦ congrArg (· ^ 2) hω
  exact (le_of_eq (integral_congr_ae he₂).symm).trans h

private lemma pullout_indicator_stopped [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (hc : ∀ ω, Continuous (M · ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0))) {r T : ℝ≥0}
    (hτT : ∀ ω, τ ω ≤ T) (hrT : r ≤ T) {S : Set Ω} (hS : MeasurableSet[F r] S) :
    P[S.indicator (fun ω ↦ M (τ ω) ω) | F r] =ᵐ[P]
      S.indicator (fun ω ↦ M (min r (τ ω)) ω) := by
  have hi := integrable_condExp.congr (stopped_eq_condExp_terminal hM hc hτ hτT).symm
  refine (condExp_indicator hi hS).trans ?_
  filter_upwards [stopped_condExp hM hc hτ hτT hrT] with ω h
  by_cases hω : ω ∈ S <;> simp [hω, h]

set_option maxHeartbeats 2000000 in
-- The stopped processes use several measure and product-space instances.
private lemma stopped_energy_bound [IsProbabilityMeasure P]
    {X M D A d Z : ℝ≥0 → Ω → ℝ} {s T : ℝ≥0} (hsT : s ≤ T)
    (hXa : Adapted F X) (hXc : ∀ ω, Continuous (X · ω))
    (hX₂ : MemLp (readProcess X) 2 (P.prod (timeMeasure T))) (hXs : MemLp (X s) 2 P)
    (hM : Martingale M F P) (hMc : ∀ ω, Continuous (M · ω)) (hM₂ : ∀ t, MemLp (M t) 2 P)
    (hA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) F P)
    (hAc : ∀ ω, Continuous (A · ω)) (hd : IsProgressive F d) (hZ : IsProgressive F Z)
    (hd₂ : MemLp (readProcess d) 2 (P.prod (timeMeasure T)))
    (hZ₂ : MemLp (readProcess Z) 2 (P.prod (timeMeasure T)))
    (hpaths : ∀ᵐ ω ∂P,
      (∀ t, X t ω = X s ω + (M t ω - M s ω) - (D t ω - D s ω)) ∧
      (∀ t : ℝ≥0, D t ω = ∫ u in (0 : ℝ)..(t : ℝ), d u.toNNReal ω) ∧
      (∀ t : ℝ≥0, A t ω = ∫ u in (0 : ℝ)..(t : ℝ), Z u.toNNReal ω ^ 2) ∧
      (IntervalIntegrable (fun u : ℝ ↦ d u.toNNReal ω) volume 0 T) ∧
      (IntervalIntegrable (fun u : ℝ ↦ Z u.toNNReal ω ^ 2) volume 0 T) ∧ X T ω ≤ 0)
    {K : ℝ} (hb : ∀ᵐ p ∂(P.prod (timeMeasure T)),
      readProcess d p ≤ K * (|readProcess X p| + |readProcess Z p|)) :
    (∫ ω, (max 0 (X s ω)) ^ 2 ∂P) ≤
      (2 * |K| + K ^ 2) * ∫ r in (s : ℝ)..(T : ℝ), ∫ ω, (max 0 (X r.toNNReal ω)) ^ 2 ∂P := by
  obtain ⟨τ, hτ, hτb, hτzero, hτpos⟩ := first_zero hXa hXc hsT
  -- Restrict to paths on which the solution difference starts positive.
  let S : Set Ω := {ω | 0 < X s ω}
  have hS : MeasurableSet[F s] S := measurableSet_lt measurable_const (hXa s)
  have hSm := F.le s S hS
  let ν : Measure ℝ := volume.restrict (Ioc (s : ℝ) T)
  let R := P.prod ν
  have hR : R ≤ P.prod (timeMeasure T) := Measure.prod_mono le_rfl
    (Measure.restrict_mono_set _ (Ioc_subset_Ioc_left s.coe_nonneg))
  have hsTR : (s : ℝ) ≤ T := by exact_mod_cast hsT
  have htime : ∀ᵐ r ∂ν, r ∈ Ioc (s : ℝ) T := ae_restrict_mem measurableSet_Ioc
  have htimeR : ∀ᵐ p ∂R, p.2 ∈ Ioc (s : ℝ) T :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (ae_of_all _ fun _ ↦ htime)
  have hrange {r : ℝ} (hr : r ∈ Ioc (s : ℝ) T) : r.toNNReal ∈ Icc s T := by
    have he := Real.coe_toNNReal _ (s.coe_nonneg.trans hr.1.le)
    constructor
    · exact_mod_cast (show (s : ℝ) ≤ (r.toNNReal : ℝ) from he.symm ▸ hr.1.le)
    · exact Real.toNNReal_le_iff_le_coe.2 hr.2
  have hτm : Measurable τ := measurable_of_Iic fun r ↦ by
    have he : τ ⁻¹' Iic r = {ω | (τ ω : WithTop ℝ≥0) ≤ r} := by
      ext ω
      change τ ω ≤ r ↔ (τ ω : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)
      exact WithTop.coe_le_coe.symm
    rw [he]
    exact F.le r _ (hτ.measurableSet_le r)
  let C : Ω → ℝ := S.indicator (X s - M s)
  let I : Ω → ℝ := S.indicator (fun ω ↦ M (τ ω) ω)
  let I₀ : Ω → ℝ := S.indicator (M s)
  let W : Ω → ℝ := C + I
  let J (r : ℝ≥0) : Ω → ℝ := C + S.indicator (fun ω ↦ M (min r (τ ω)) ω)
  let active (r : ℝ≥0) := S ∩ {ω | (r : WithTop ℝ≥0) ≤ τ ω}
  let v (r : ℝ≥0) : Ω → ℝ := (active r).indicator (d r)
  let q (r : ℝ≥0) : Ω → ℝ := (active r).indicator (fun ω ↦ Z r ω ^ 2)
  let V (r : ℝ≥0) (ω : Ω) := ∫ u in (s : ℝ)..(r : ℝ), v u.toNNReal ω
  let U (r : ℝ≥0) : Ω → ℝ := (active r).indicator (X r)
  have hAmeas : MeasurableSet {p : Ω × ℝ | p.1 ∈ active p.2.toNNReal} := by
    have he : {p : Ω × ℝ | p.1 ∈ active p.2.toNNReal} =
        Prod.fst ⁻¹' S ∩ {p | p.2.toNNReal ≤ τ p.1} := by
      ext p
      change (p.1 ∈ S ∧ (p.2.toNNReal : WithTop ℝ≥0) ≤ (τ p.1 : WithTop ℝ≥0)) ↔
        (p.1 ∈ S ∧ p.2.toNNReal ≤ τ p.1)
      exact and_congr_right fun _ ↦ WithTop.coe_le_coe
    rw [he]
    exact (measurable_fst hSm).inter (measurableSet_le
      (measurable_real_toNNReal.comp measurable_snd) (hτm.comp measurable_fst))
  have hvm : Measurable (readProcess v) := (measurable_readProcess hd).indicator hAmeas
  have hvmr (r : ℝ) (hr : r ∈ Ioc (s : ℝ) T) :
      Measurable[F r.toNNReal] (v r.toNNReal) :=
    (hd.adapted _).indicator ((F.mono (hrange hr).1 S hS).inter (hτ.measurableSet_ge _))
  have hv₂ : MemLp (readProcess v) 2 R := by
    apply (hd₂.mono_measure hR).norm.mono' hvm.aestronglyMeasurable
    exact ae_of_all _ fun p ↦ by
      by_cases h : p.1 ∈ active p.2.toNNReal <;> simp [v, readProcess, h, Real.norm_eq_abs]
  have hq₁ : Integrable (readProcess q) R := by
    apply (hZ₂.mono_measure hR).integrable_sq.mono'
      (((measurable_readProcess hZ).pow_const 2).indicator hAmeas).aestronglyMeasurable
    exact ae_of_all _ fun p ↦ by
      by_cases h : p.1 ∈ active p.2.toNNReal <;>
        simp [readProcess, h, Real.norm_of_nonneg (sq_nonneg _), sq_nonneg]
  have hC₂ := indicator_memLp (hXs.sub (hM₂ s)) hSm
  have hτT (ω : Ω) := (hτb ω).2
  have hMt₂ := memLp_evaluate_stopped hM hMc hτ hτT (hM₂ T)
  have hI₂ := indicator_memLp hMt₂ hSm
  have hI₀₂ := indicator_memLp (hM₂ s) hSm
  have hW₂ : MemLp W 2 P := hC₂.add hI₂
  have hCm (r : ℝ≥0) (hr : s ≤ r) : StronglyMeasurable[F r] C :=
    (((hXa s).sub (hM.stronglyMeasurable s).measurable).indicator hS).stronglyMeasurable.mono
      (F.mono hr)
  have hcond (r : ℝ≥0) (hr : r ∈ Icc s T) : P[W | F r] =ᵐ[P] J r := by
    change P[C + I | F r] =ᵐ[P] _
    refine (condExp_add (hC₂.integrable (by norm_num)) (hI₂.integrable (by norm_num)) _).trans ?_
    rw [condExp_of_stronglyMeasurable (F.le r) (hCm r hr.1) (hC₂.integrable (by norm_num))]
    exact (pullout_indicator_stopped hM hMc hτ hτT hr.2 (F.mono hr.1 S hS)).mono
      fun ω h ↦ congrArg (C ω + ·) h
  have hJM : Measurable (readProcess J) := by
    have hm := measurable_readProcess
      (hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc).isProgressive
    have h₁ := (measurable_real_toNNReal.comp measurable_snd).min (hτm.comp measurable_fst)
    have h₂ : Measurable (fun p : Ω × ℝ ↦ M (min p.2.toNNReal (τ p.1)) p.1) := by
      simpa only [Function.comp_def, readProcess, Real.toNNReal_coe] using
        hm.comp (measurable_fst.prodMk (NNReal.continuous_coe.measurable.comp h₁))
    exact (((hCm s le_rfl).measurable.mono (F.le s) le_rfl).comp measurable_fst).add
      (h₂.indicator (measurable_fst hSm))
  have hJ₂ := memLp_of_second_moments (P := P) (s := s) (t := T) hJM
    (fun r hr ↦ ⟨(memLp_congr_ae (hcond _ (hrange hr))).mp (hW₂.condExp (by norm_num)),
      integral_condExp_sq_le hW₂ (hcond _ (hrange hr))⟩)
  have hclip (f : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (hr : s ≤ r) (ω : Ω) :
      (∫ u in (s : ℝ)..(r : ℝ), (active u.toNNReal).indicator (f u.toNNReal) ω) =
        S.indicator (fun ω ↦ ∫ u in (s : ℝ)..(min r (τ ω) : ℝ≥0), f u.toNNReal ω) ω := by
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      have hmin : (min r (τ ω) : ℝ≥0) ∈ Icc s r :=
        ⟨le_min hr (hτb ω).1, min_le_left _ _⟩
      have hi : ((min r (τ ω) : ℝ≥0) : ℝ) ∈ Icc (s : ℝ) (r : ℝ) := by
        exact ⟨by exact_mod_cast hmin.1, by exact_mod_cast hmin.2⟩
      rw [← intervalIntegral.integral_indicator hi]
      apply intervalIntegral.integral_congr
      intro u hu
      have hur : u ≤ (r : ℝ) := by
        rw [uIcc_of_le (show (s : ℝ) ≤ r by exact_mod_cast hr)] at hu
        exact hu.2
      have hv : u ≤ ((min r (τ ω) : ℝ≥0) : ℝ) ↔ u ≤ (τ ω : ℝ) := by
        rw [NNReal.coe_min, le_min_iff]
        exact and_iff_right hur
      have he : u.toNNReal ≤ τ ω ↔ u ≤ ((min r (τ ω) : ℝ≥0) : ℝ) :=
        Real.toNNReal_le_iff_le_coe.trans hv.symm
      simp only [active, indicator, mem_inter_iff, mem_ofPred_eq, hω, true_and,
        WithTop.coe_le_coe, he]
    · simp [active, hω]
  have hparts (f : ℝ → ℝ) (r : ℝ≥0) (hr : r ∈ Icc s T)
      (hf : IntervalIntegrable f volume 0 T) :
      (∫ u in (s : ℝ)..(r : ℝ), f u) =
        (∫ u in (0 : ℝ)..(r : ℝ), f u) - (∫ u in (0 : ℝ)..(s : ℝ), f u) := by
    have hI (v : ℝ≥0) (hv : v ≤ T) : IntervalIntegrable f volume 0 v :=
      hf.mono_set (by
        rw [uIcc_of_le v.coe_nonneg, uIcc_of_le T.coe_nonneg]
        exact Icc_subset_Icc_right (by exact_mod_cast hv))
    exact (intervalIntegral.integral_interval_sub_left (hI r hr.2) (hI s hsT)).symm
  have hpathsR := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hpaths
  -- The stopped difference is the conditional expectation process minus the stopped drift.
  have hJV : ∀ᵐ p ∂R, readProcess (J - V) p = readProcess U p := by
    filter_upwards [hpathsR, htimeR] with p hw hr
    have hRr := hrange hr
    have hmin : min p.2.toNNReal (τ p.1) ∈ Icc s T :=
      ⟨le_min hRr.1 (hτb p.1).1, (min_le_left _ _).trans hRr.2⟩
    change J p.2.toNNReal p.1 - V p.2.toNNReal p.1 = _
    rw [show V p.2.toNNReal p.1 = _ from hclip d _ hRr.1 p.1]
    by_cases hω : p.1 ∈ S
    · rw [indicator_of_mem hω, hparts _ _ hmin hw.2.2.2.1, ← hw.2.1, ← hw.2.1]
      by_cases hle : p.2.toNNReal ≤ τ p.1
      · have hm : p.1 ∈ active p.2.toNNReal := ⟨hω, WithTop.coe_le_coe.mpr hle⟩
        simp [J, C, U, readProcess, hω, hm, min_eq_left hle]
        linarith only [hw.1 p.2.toNNReal]
      · have hm : p.1 ∉ active p.2.toNNReal := fun hh ↦ hle (WithTop.coe_le_coe.mp hh.2)
        simp [J, C, U, readProcess, hω, hm, min_eq_right (le_of_not_ge hle)]
        linarith only [hw.1 (τ p.1), hτzero p.1 hω hw.2.2.2.2.2]
    · simp [J, C, active, U, readProcess, hω]
  have hWV : W =ᵐ[P] V T := by
    filter_upwards [hpaths] with ω hw
    rw [show V T ω = _ from hclip d _ hsT ω]
    by_cases hω : ω ∈ S
    · simp only [indicator_of_mem hω, min_eq_right (hτT ω)]
      rw [hparts _ _ (hτb ω) hw.2.2.2.1, ← hw.2.1, ← hw.2.1]
      simp [W, C, I, hω]
      linarith only [hw.1 (τ ω), hτzero ω hω hw.2.2.2.2.2]
    · simp [W, C, I, hω]
  -- Optional stopping for the square minus integrated variance gives the stopped energy.
  have hqE : (∫ ω, I ω ^ 2 ∂P) - ∫ ω, I₀ ω ^ 2 ∂P = ∫ p, readProcess q p ∂R := by
    have hc (ω : Ω) := ((hMc ω).pow 2).sub (hAc ω)
    have hi := integrable_condExp.congr (stopped_eq_condExp_terminal hA hc hτ hτT).symm
    have ha₁ : Integrable (A s) P := by
      convert (hM₂ s).integrable_sq.sub (hA.integrable s) using 1
      ext ω
      simp only [Pi.sub_apply]
      ring
    have ha₂ : Integrable (fun ω ↦ A (τ ω) ω) P := by
      convert hMt₂.integrable_sq.sub hi using 1
      ext ω
      simp only [Pi.sub_apply]
      ring
    have he' : (∫ ω in S, M s ω ^ 2 - A s ω ∂P) =
        ∫ ω in S, M (τ ω) ω ^ 2 - A (τ ω) ω ∂P := by
      rw [← setIntegral_condExp (F.le s) hi hS]
      refine integral_congr_ae (ae_mono Measure.restrict_le_self ?_)
      filter_upwards [stopped_condExp hA hc hτ hτT hsT] with ω hω
      simpa [min_eq_left (hτb ω).1] using hω.symm
    rw [integral_sub (hM₂ s).integrable_sq.integrableOn ha₁.integrableOn,
      integral_sub hMt₂.integrable_sq.integrableOn ha₂.integrableOn] at he'
    have hqtime : (∫ p, readProcess q p ∂R) =
        (∫ ω in S, A (τ ω) ω ∂P) - ∫ ω in S, A s ω ∂P := by
      rw [integral_prod _ hq₁, ← integral_sub ha₂.integrableOn ha₁.integrableOn,
        ← integral_indicator hSm]
      apply integral_congr_ae
      filter_upwards [hpaths] with ω hw
      change (∫ u, q u.toNNReal ω ∂ν) = _
      rw [← intervalIntegral.integral_of_le hsTR]
      rw [show (∫ u in (s : ℝ)..(T : ℝ), q u.toNNReal ω) = _ from
        hclip (fun r ω ↦ Z r ω ^ 2) T hsT ω]
      by_cases hω : ω ∈ S
      · simp only [indicator_of_mem hω, min_eq_right (hτT ω)]
        rw [hparts _ _ (hτb ω) hw.2.2.2.2.1, ← hw.2.2.1, ← hw.2.2.1]
      · simp [hω]
    have hIeq (f : Ω → ℝ) : (fun ω ↦ (S.indicator f ω) ^ 2) =
        S.indicator (fun ω ↦ f ω ^ 2) := by
      ext ω
      by_cases h : ω ∈ S <;> simp [h]
    simp only [I, I₀, hIeq, integral_indicator hSm]
    linarith only [he', hqtime]
  have hIcond : P[I | F s] =ᵐ[P] I₀ := by
    filter_upwards [pullout_indicator_stopped hM hMc hτ hτT hsT hS] with ω h
    by_cases hω : ω ∈ S
    · simpa only [I, I₀, indicator_of_mem hω, min_eq_left (hτb ω).1] using h
    · simpa only [I, I₀, indicator_of_notMem hω] using h
  have hcross := integral_mul_condExp (F.le s) (hCm s le_rfl)
    (hI₂.integrable (by norm_num)) (hC₂.integrable_mul hI₂) hIcond
  have hWsq : (∫ ω, W ω ^ 2 ∂P) =
      (∫ ω, (max 0 (X s ω)) ^ 2 ∂P) + ∫ p, readProcess q p ∂R := by
    have hWsq := integral_sq_add hC₂ hI₂
    have hJsq := integral_sq_add hC₂ hI₀₂
    change (∫ ω, W ω ^ 2 ∂P) = _ at hWsq
    have he : (fun ω ↦ C ω + I₀ ω) = fun ω ↦ max 0 (X s ω) := by
      ext ω
      by_cases h : ω ∈ S
      · simp [C, I₀, h, max_eq_right (le_of_lt (show 0 < X s ω from h))]
      · simp [C, I₀, h, max_eq_left (le_of_not_gt (show ¬ 0 < X s ω from h))]
    have hJpos : (∫ ω, (C ω + I₀ ω) ^ 2 ∂P) = ∫ ω, (max 0 (X s ω)) ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ congrArg (· ^ 2) (congrFun he ω))
    linarith only [hWsq, hJsq, hJpos, hcross, hqE]
  have hXp := (hXa.stronglyAdapted.isStronglyProgressive_of_continuous hXc).isProgressive
  have hUm : Measurable (readProcess U) := (measurable_readProcess hXp).indicator hAmeas
  have hU₂ : MemLp (readProcess U) 2 R :=
    (hX₂.mono_measure hR).norm.mono' hUm.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      by_cases h : p.1 ∈ active p.2.toNNReal <;> simp [U, readProcess, h, Real.norm_eq_abs])
  have hV₂ : MemLp (readProcess V) 2 R := by
    apply (memLp_congr_ae (f := readProcess J - readProcess U) ?_).mp (hJ₂.sub hU₂)
    filter_upwards [hJV] with p hp
    change readProcess J p - readProcess V p = readProcess U p at hp
    change readProcess J p - readProcess U p = readProcess V p
    linarith only [hp]
  have hJVint := integral_terminal_mul_primitive hvmr hW₂ hJ₂ hv₂ hsT
    (fun r hr ↦ hcond _ (hrange hr))
  have hVint := integral_primitive_sq hsT hv₂ hV₂
  change (∫ ω, W ω * V T ω ∂P) = _ at hJVint
  change (∫ ω, V T ω ^ 2 ∂P) = 2 * ∫ p, readProcess v p * readProcess V p ∂R at hVint
  -- At the first zero the terminal martingale value equals the accumulated drift.
  have heW : (∫ ω, W ω ^ 2 ∂P) = 2 * ∫ p, readProcess U p * readProcess v p ∂R := by
    have h₁ : (∫ ω, W ω * V T ω ∂P) = ∫ ω, W ω ^ 2 ∂P :=
      integral_congr_ae (hWV.mono fun ω h ↦ by dsimp only; rw [← h, pow_two])
    have h₂ : (∫ ω, V T ω ^ 2 ∂P) = ∫ ω, W ω ^ 2 ∂P :=
      integral_congr_ae (hWV.symm.mono fun ω h ↦ congrArg (· ^ 2) h)
    have h₃ : (∫ p, readProcess J p * readProcess v p ∂R) -
        (∫ p, readProcess v p * readProcess V p ∂R) =
          ∫ p, readProcess U p * readProcess v p ∂R := by
      have hj : Integrable (fun p ↦ readProcess J p * readProcess v p) R :=
        hJ₂.integrable_mul hv₂
      have hv : Integrable (fun p ↦ readProcess v p * readProcess V p) R :=
        hv₂.integrable_mul hV₂
      rw [← integral_sub hj hv]
      exact integral_congr_ae (hJV.mono fun p hp ↦ by
        change readProcess J p - readProcess V p = readProcess U p at hp
        dsimp only
        rw [← hp]
        ring)
    linarith only [h₁, h₂, h₃, hJVint, hVint]
  let C₀ := 2 * |K| + K ^ 2
  let Upos (r : ℝ≥0) (ω : Ω) := max 0 (X r ω)
  have hUposm : Measurable (readProcess Upos) := measurable_const.max (measurable_readProcess hXp)
  have hUpos₂ : MemLp (readProcess Upos) 2 R :=
    (hX₂.mono_measure hR).norm.mono' hUposm.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      simpa only [Upos, readProcess, Real.norm_eq_abs, abs_of_nonneg (le_max_left (0 : ℝ) _)] using
        max_le (abs_nonneg _) (le_abs_self (X p.2.toNNReal p.1)))
  have hprod : Integrable (fun p ↦ 2 * (readProcess U p * readProcess v p)) R :=
    (hU₂.integrable_mul hv₂).const_mul 2
  have hle : (∫ p, 2 * (readProcess U p * readProcess v p) - readProcess q p ∂R) ≤
      ∫ p, C₀ * readProcess Upos p ^ 2 ∂R := by
    refine integral_mono_ae (hprod.sub hq₁) (hUpos₂.integrable_sq.const_mul C₀) ?_
    filter_upwards [ae_mono hR hb, htimeR] with p hp ht
    by_cases h : p.1 ∈ active p.2.toNNReal
    · have hp₀ := hτpos p.1 h.1 p.2.toNNReal
        ⟨(hrange ht).1, WithTop.coe_le_coe.mp h.2⟩
      simp only [readProcess, U, v, q, indicator_of_mem h, Upos, max_eq_right hp₀]
      dsimp [readProcess] at hp
      rw [abs_of_nonneg hp₀] at hp
      have hK := mul_le_mul_of_nonneg_right (le_abs_self K)
        (add_nonneg hp₀ (abs_nonneg (Z p.2.toNNReal p.1)))
      have hh := mul_le_mul_of_nonneg_left (hp.trans hK)
        (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hp₀)
      dsimp [C₀]
      nlinarith only [hh, sq_nonneg (|K| * X p.2.toNNReal p.1 - |Z p.2.toNNReal p.1|),
        sq_abs K, sq_abs (Z p.2.toNNReal p.1)]
    · simp only [readProcess, U, v, q, indicator_of_notMem h, mul_zero, sub_zero]
      positivity
  rw [integral_sub hprod hq₁, integral_const_mul, integral_const_mul] at hle
  change _ ≤ C₀ * ∫ p, readProcess Upos p ^ 2 ∂R at hle
  rw [integral_prod_symm _ hUpos₂.integrable_sq] at hle
  rw [intervalIntegral.integral_of_le hsTR]
  exact (show _ ≤ C₀ * ∫ r, ∫ ω, Upos r.toNNReal ω ^ 2 ∂P ∂ν by
    linarith only [hWsq, heW, hle])

/-! ## Comparison -/

private lemma ito_sub_ae [IsProbabilityMeasure P] (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {H K : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H) (hK : IsProgressive F K)
    (t : ℝ≥0) (hH₂ : MemLp (readProcess H) 2 (P.prod (timeMeasure t)))
    (hK₂ : MemLp (readProcess K) 2 (P.prod (timeMeasure t))) :
    itoIntegral P F B (H - K) t =ᵐ[P]
      fun ω ↦ itoIntegral P F B H t ω - itoIntegral P F B K t ω := by
  have hek : (-1 : ℝ) • K = -K := by ext r ω; simp
  have hn : IsProgressive F ((-1 : ℝ) • K) := by
    rw [hek]
    intro r
    let instPastMeasurableSpace : MeasurableSpace Ω := F r
    change Measurable (-(fun p : Iic r × Ω ↦ K p.1 p.2))
    exact (hK r).neg
  have h₂ : MemLp (readProcess ((-1 : ℝ) • K)) 2 (P.prod (timeMeasure t)) := by
    rw [hek]
    exact hK₂.neg
  have ha := itoIntegral_add hB hBF hInd hH hn t
    (memLp_to_energy hH hH₂) (memLp_to_energy hn h₂)
  have hs := itoIntegral_smul hB hBF hInd hK (-1 : ℝ) t (memLp_to_energy hK hK₂)
  have he : H + (-1 : ℝ) • K = H - K := by
    ext r ω
    simp [sub_eq_add_neg]
  rw [he] at ha
  filter_upwards [ha, hs] with ω h₁ h₂
  rw [h₁, h₂, neg_one_mul, sub_eq_add_neg]

private lemma readProcess_ae_eq [IsProbabilityMeasure P] {U V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hU : IsProgressive F U) (hV : IsProgressive F V) (h : ∀ r ≤ T, U r =ᵐ[P] V r) :
    readProcess U =ᵐ[P.prod (timeMeasure T)] readProcess V := by
  have hm := measurableSet_eq_fun (measurable_readProcess hU) (measurable_readProcess hV)
  refine (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 ?_)
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr ↦ ?_)
  exact h r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)

end

set_option maxHeartbeats 2000000 in
-- Elaborating the comparison combines the solution equations with two continuous martingales.
/-- **Comparison theorem for one-dimensional BSDEs** (Peng 1992; El Karoui–Peng–Quenez 1997). Under
the hypotheses of `bsde_existsUnique` on two generators `g₁, g₂` and two terminal values
`ξ₁, ξ₂`, if `ξ₁ ≥ ξ₂` almost surely and, for each `(t, y, z)`, `g₁(t, y, z) ≥ g₂(t, y, z)`
almost surely, then the solutions satisfy `Y¹_t ≥ Y²_t` almost surely for every `t ∈ [0, T]`.
S. Peng, Proc. ICM 2010, Vol. I, Theorem 1.2. -/
public theorem bsde_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBcont : ∀ ω, Continuous fun t ↦ B t ω)
    (hF : IsAugmentedBrownianFiltration P F B) {T : ℝ≥0} {g₁ g₂ : ℝ≥0 → Ω → ℝ → ℝ → ℝ}
    (hg₁_prog : ∀ y z, IsProgressive F fun t ω ↦ g₁ t ω y z)
    (hg₂_prog : ∀ y z, IsProgressive F fun t ω ↦ g₂ t ω y z)
    (hg₁_sq : ∀ y z, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g₁ u.toNNReal ω y z‖ₑ ^ 2) ∂P ≠ ∞)
    (hg₂_sq : ∀ y z, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g₂ u.toNNReal ω y z‖ₑ ^ 2) ∂P ≠ ∞)
    {μ : ℝ} (hg₁_lip : ∀ t ω y y' z z', |g₁ t ω y z - g₁ t ω y' z'| ≤ μ * (|y - y'| + |z - z'|))
    (hg₂_lip : ∀ t ω y y' z z', |g₂ t ω y z - g₂ t ω y' z'| ≤ μ * (|y - y'| + |z - z'|))
    {ξ₁ ξ₂ : Ω → ℝ} (hξ₁m : Measurable[F T] ξ₁) (hξ₁ : MemLp ξ₁ 2 P)
    (hξ₂m : Measurable[F T] ξ₂) (hξ₂ : MemLp ξ₂ 2 P) (hξ : ∀ᵐ ω ∂P, ξ₂ ω ≤ ξ₁ ω)
    (hg : ∀ t y z, ∀ᵐ ω ∂P, g₂ t ω y z ≤ g₁ t ω y z) {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBSDESolution P F B T g₁ ξ₁ Y₁ Z₁) (h₂ : IsBSDESolution P F B T g₂ ξ₂ Y₂ Z₂) :
    ∀ t ≤ T, ∀ᵐ ω ∂P, Y₂ t ω ≤ Y₁ t ω
    := by
  obtain ⟨hY₁, hZ₁, hY₁q, hZ₁q, h₁int, h₁eq⟩ := h₁
  obtain ⟨hY₂, hZ₂, hY₂q, hZ₂q, h₂int, h₂eq⟩ := h₂
  have hpre := hB.toIsPreBrownianReal
  have hBF := augmented_adapted hF
  have hInd := augmented_indep hpre hF
  let Y := Y₂ - Y₁
  let H := Z₂ - Z₁
  let Z := restrictIoc H T
  let gY₁ (r : ℝ≥0) (ω : Ω) := g₁ r ω (Y₁ r ω) (Z₁ r ω)
  let gY₂ (r : ℝ≥0) (ω : Ω) := g₂ r ω (Y₂ r ω) (Z₂ r ω)
  let d₀ := gY₂ - gY₁
  let d := restrictIoc d₀ T
  have hY : IsProgressive F Y := hY₂.sub hY₁
  have hH : IsProgressive F H := hZ₂.sub hZ₁
  have hZ := progressive_cut hH T
  have hYq := (memLp_readProcess hY₂ T hY₂q).sub (memLp_readProcess hY₁ T hY₁q)
  have hZ₁L := memLp_readProcess hZ₁ T hZ₁q
  have hZ₂L := memLp_readProcess hZ₂ T hZ₂q
  have hHL := hZ₂L.sub hZ₁L
  have hZL (r : ℝ≥0) := memLp_cut hH hHL r
  have henergy (r : ℝ≥0) := energy_cut hH hHL r
  have hgY₁ := progressive_generator hg₁_prog (continuous_generator hg₁_lip) hY₁ hZ₁
  have hgY₂ := progressive_generator hg₂_prog (continuous_generator hg₂_lip) hY₂ hZ₂
  have hd₀ : IsProgressive F d₀ := hgY₂.sub hgY₁
  have hd := progressive_cut hd₀ T
  have hd₀L := (memLp_generator hg₂_lip hg₂_prog hY₂ hZ₂
      (memLp_readProcess (hg₂_prog 0 0) T (hg₂_sq 0 0)) (memLp_readProcess hY₂ T hY₂q) hZ₂L).sub
    (memLp_generator hg₁_lip hg₁_prog hY₁ hZ₁
      (memLp_readProcess (hg₁_prog 0 0) T (hg₁_sq 0 0)) (memLp_readProcess hY₁ T hY₁q) hZ₁L)
  have hdL (r : ℝ≥0) := memLp_cut hd₀ hd₀L r
  have hrawM := martingale_itoIntegral_of_isProgressive hpre hBF hInd hZ henergy
  obtain ⟨M₀, hM₀c, hM₀e⟩ := itoIntegral_continuous_modification
    ⟨hpre, ae_of_all P hBcont⟩ hBF hInd hZ henergy
  obtain ⟨M, hMa, hMc, hMe⟩ := adapted_continuous_version hF
    (fun r ↦ (hrawM.stronglyMeasurable r).measurable) hM₀c hM₀e
  have hM := hrawM.congr hMa.stronglyAdapted (fun r ↦ (hMe r).symm)
  have hM₂ (r : ℝ≥0) : MemLp (M r) 2 P :=
    (memLp_congr_ae (hMe r)).mpr (memLp_itoIntegral P F B Z r)
  obtain ⟨A, hAa, hAc, hAe⟩ := continuous_primitive hF
    (d := fun r ω ↦ Z r ω ^ 2) (fun r ↦ (hZ r).pow_const 2)
    (fun r ↦ (hZL r).integrable_sq)
  have hQ : Martingale (fun r ω ↦ M r ω ^ 2 - A r ω) F P := by
    apply (martingale_bracket hpre hBF hInd hZ henergy).congr
    · exact fun r ↦ (((hMa r).pow_const 2).sub (hAa r)).stronglyMeasurable
    · intro r
      filter_upwards [hMe r, hAe] with ω he ha
      simp only [he, ha.1 r]
      rfl
  obtain ⟨D, hDa, hDc, hDe⟩ := continuous_primitive hF hd
    (fun r ↦ (hdL r).integrable (by norm_num))
  have hD₂ (r : ℝ≥0) : MemLp (D r) 2 P :=
    (memLp_congr_ae (hDe.mono fun ω h ↦ h.1 r)).mpr (memLp_primitive_at hd (hdL r))
  have hMsub (r : ℝ≥0) (hr : r ≤ T) :
      M r =ᵐ[P] fun ω ↦ itoIntegral P F B Z₂ r ω - itoIntegral P F B Z₁ r ω := by
    have hmon : P.prod (timeMeasure r) ≤ P.prod (timeMeasure T) :=
      Measure.prod_mono le_rfl
        (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right (by exact_mod_cast hr)))
    exact (hMe r).trans ((ito_cut_ae hpre hBF hInd hr).trans
      (ito_sub_ae hB hBF hInd hZ₂ hZ₁ r (hZ₂L.mono_measure hmon) (hZ₁L.mono_measure hmon)))
  have hYrep (r : ℝ≥0) (hr : r ≤ T) :
      Y r =ᵐ[P] fun ω ↦ (ξ₂ ω - ξ₁ ω) + (M r ω - M T ω) + (D T ω - D r ω) := by
    have hrT : (r : ℝ) ≤ T := by exact_mod_cast hr
    filter_upwards [h₁eq r hr, h₂eq r hr, hMsub r hr, hMsub T le_rfl,
      hDe, h₁int, h₂int] with ω e₁ e₂ emr emT eh hi₁ hi₂
    have hi (i : ℝ → ℝ) (hi : IntervalIntegrable i volume 0 T) :
        IntervalIntegrable i volume (r : ℝ) T := hi.mono_set (by
          rw [uIcc_of_le hrT, uIcc_of_le T.coe_nonneg]
          exact Icc_subset_Icc_left r.coe_nonneg)
    have hsum :
        D T ω - D r ω = (∫ u in (r : ℝ)..T, gY₂ u.toNNReal ω) -
          ∫ u in (r : ℝ)..T, gY₁ u.toNNReal ω := by
      rw [eh.1 T, eh.1 r, intervalIntegral.integral_interval_sub_left (eh.2 T) (eh.2 r),
        ← intervalIntegral.integral_sub (hi _ hi₂) (hi _ hi₁)]
      apply intervalIntegral.integral_congr_ae
      refine ae_of_all _ fun u hu ↦ ?_
      rw [uIoc_of_le hrT] at hu
      have he : u.toNNReal ∈ Ioc 0 T :=
        ⟨Real.toNNReal_pos.2 (r.coe_nonneg.trans_lt hu.1), Real.toNNReal_le_iff_le_coe.2 hu.2⟩
      simp [restrictIoc, he, d₀, gY₁, gY₂]
    change Y₂ r ω - Y₁ r ω = _
    dsimp only [gY₁, gY₂] at hsum
    linarith only [hsum, e₁, e₂, emr, emT]
  let X (r : ℝ≥0) (ω : Ω) := Y 0 ω + (M r ω - M 0 ω) - (D r ω - D 0 ω)
  have hXa : Adapted F X := fun r ↦
    (((hY.adapted 0).mono (F.mono (show (0 : ℝ≥0) ≤ r from zero_le)) le_rfl).add
      ((hMa r).sub ((hMa 0).mono (F.mono (show (0 : ℝ≥0) ≤ r from zero_le)) le_rfl))).sub
    ((hDa r).sub ((hDa 0).mono (F.mono (show (0 : ℝ≥0) ≤ r from zero_le)) le_rfl))
  have hXc (ω : Ω) : Continuous (X · ω) :=
    (continuous_const.add ((hMc ω).sub continuous_const)).sub ((hDc ω).sub continuous_const)
  have hXp := (hXa.stronglyAdapted.isStronglyProgressive_of_continuous hXc).isProgressive
  have hXeq (r : ℝ≥0) (hr : r ≤ T) : X r =ᵐ[P] Y r := by
    filter_upwards [hYrep r hr, hYrep 0 (show 0 ≤ T from zero_le)] with ω h₁ h₂
    change Y 0 ω + (M r ω - M 0 ω) - (D r ω - D 0 ω) = Y r ω
    linarith only [h₁, h₂]
  have hξΔ : MemLp (ξ₂ - ξ₁) 2 P :=
    (hξ₂.norm.add hξ₁.norm).mono'
      ((hξ₂m.sub hξ₁m).mono (F.le T) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ norm_sub_le (ξ₂ ω) (ξ₁ ω))
  have hX₂ (r : ℝ≥0) (hr : r ≤ T) : MemLp (X r) 2 P :=
    (memLp_congr_ae ((hXeq r hr).trans (hYrep r hr))).mpr
      ((hξΔ.add ((hM₂ r).sub (hM₂ T))).add ((hD₂ T).sub (hD₂ r)))
  have hXT : ∀ᵐ ω ∂P, X T ω ≤ 0 := by
    filter_upwards [hXeq T le_rfl, hYrep T le_rfl, hξ] with ω h₁ h₂ h₃
    linarith only [h₁, h₂, h₃]
  have hXY := readProcess_ae_eq hXp hY hXeq
  have hXL : MemLp (readProcess X) 2 (P.prod (timeMeasure T)) := (memLp_congr_ae hXY).mpr hYq
  have heclip : ∀ᵐ p ∂(P.prod (timeMeasure T)), p.2.toNNReal ∈ Ioc 0 T := by
    have h := (Measure.quasiMeasurePreserving_snd
      (μ := P) (ν := timeMeasure T)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h] with p hp
    exact ⟨Real.toNNReal_pos.2 hp.1, Real.toNNReal_le_iff_le_coe.2 hp.2⟩
  have hb : ∀ᵐ p ∂(P.prod (timeMeasure T)),
      readProcess d p ≤ μ * (|readProcess X p| + |readProcess Z p|) := by
    filter_upwards [ae_drift_bound (T := T) hg₁_lip hg₂_lip hg₁_prog hg₂_prog hg
      hY₁ hZ₁ hY₂ hZ₂, hXY, heclip] with p h₁ h₂ h₃
    change readProcess X p = readProcess Y p at h₂
    rw [h₂]
    simpa only [d, d₀, gY₁, gY₂, Z, Y, H, readProcess, restrictIoc,
      indicator_of_mem h₃, Pi.sub_apply] using h₁
  have hpath (s : ℝ≥0) : ∀ᵐ ω ∂P,
      (∀ t, X t ω = X s ω + (M t ω - M s ω) - (D t ω - D s ω)) ∧
      (∀ t : ℝ≥0, D t ω = ∫ u in (0 : ℝ)..(t : ℝ), d u.toNNReal ω) ∧
      (∀ t : ℝ≥0, A t ω = ∫ u in (0 : ℝ)..(t : ℝ), Z u.toNNReal ω ^ 2) ∧
      (IntervalIntegrable (fun u : ℝ ↦ d u.toNNReal ω) volume 0 T) ∧
      (IntervalIntegrable (fun u : ℝ ↦ Z u.toNNReal ω ^ 2) volume 0 T) ∧ X T ω ≤ 0 := by
    filter_upwards [hDe, hAe, hXT] with ω hdω haω htω
    exact ⟨fun r ↦ by dsimp [X]; ring, hdω.1, haω.1, hdω.2 T, haω.2 T, htω⟩
  let f (r : ℝ) := ∫ ω, (max 0 (X r.toNNReal ω)) ^ 2 ∂P
  let K := 2 * |μ| + μ ^ 2
  have hfn (r : ℝ) : 0 ≤ f r := integral_nonneg fun _ ↦ sq_nonneg _
  have hposLp : MemLp (readProcess fun r ω ↦ max 0 (X r ω)) 2 (P.prod (timeMeasure T)) :=
    hXL.norm.mono' (measurable_const.max (measurable_readProcess hXp)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        simpa only [readProcess, Real.norm_eq_abs, abs_of_nonneg (le_max_left (0 : ℝ) _)] using
          max_le (abs_nonneg _) (le_abs_self (X p.2.toNNReal p.1)))
  have hfi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).2
      hposLp.integrable_sq.integral_prod_right
  have hzero := reverse_gronwall T.coe_nonneg (show 0 ≤ K by dsimp [K]; positivity) hfi hfn
    (fun r hr ↦ by
      have hrT := Real.toNNReal_le_iff_le_coe.2 hr.2
      have he := stopped_energy_bound hrT hXa hXc hXL (hX₂ _ hrT)
        hM hMc hM₂ hQ hAc hd hZ (hdL T) (hZL T) (hpath r.toNNReal) hb
      simpa only [Real.coe_toNNReal _ hr.1] using he)
  intro t ht
  have h₀ : (∫ ω, (max 0 (X t ω)) ^ 2 ∂P) = 0 := by
    simpa only [f, Real.toNNReal_coe] using hzero t ⟨t.coe_nonneg, by exact_mod_cast ht⟩
  have hi : MemLp (fun ω ↦ max 0 (X t ω)) 2 P := (hX₂ t ht).norm.mono'
    (measurable_const.max ((hXa t).mono (F.le t) le_rfl)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (le_max_left (0 : ℝ) _)] using
        max_le (abs_nonneg _) (le_abs_self (X t ω)))
  have hp := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun ω ↦ sq_nonneg (max 0 (X t ω)))
    hi.integrable_sq).mp h₀
  filter_upwards [hp, hXeq t ht] with ω h₁ h₂
  have he : max 0 (X t ω) = 0 := sq_eq_zero_iff.mp h₁
  have hle : X t ω ≤ 0 := he ▸ le_max_right 0 (X t ω)
  change X t ω = Y₂ t ω - Y₁ t ω at h₂
  linarith only [hle, h₂]

end MathlibExt.Probability.BSDEWanted
