/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Step
public import Mathlib.MeasureTheory.Function.L2Space
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
import MathlibExt.Probability.Distributions.GaussianL2Limit
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compactness of spatial slices

First take a weak subsequence in `L²`. Testing with indicators of compact interior sets controls
the averages in the spatial estimate. The resulting fourth moment bound on differences gives
strong convergence of the squares, which include the densities reconstructed from square roots.
-/

open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

section Weak

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- A sequence of real `L²` representatives with uniformly bounded second moments has a
subsequence whose product integrals converge against every `L²` test. Apply
`exists_subseq_tendsto_real_dual_of_norm_le` to the Hilbert space of equivalence classes. -/
public theorem weak_integrals
    {u : ℕ → X → ℝ} (hu : ∀ j, MemLp (u j) 2 μ) {B : ℝ}
    (hb : ∀ j, (∫ x, u j x ^ 2 ∂μ) ≤ B) :
    ∃ v : X → ℝ, MemLp v 2 μ ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ g : X → ℝ, MemLp g 2 μ →
        Tendsto (fun i => ∫ x, u (σ i) x * g x ∂μ) atTop (𝓝 (∫ x, v x * g x ∂μ)) := by
  have h (i : ℕ) : ‖(hu i).toLp (u i)‖ ≤ √B :=
    (CDIS.norm_toLp_two (hu i)).trans_le (Real.sqrt_le_sqrt (hb i))
  obtain ⟨σ, hσ, v, hv⟩ := exists_subseq_tendsto_real_dual_of_norm_le h
  refine ⟨v, Lp.memLp v, σ, hσ, ?_⟩
  intro g hg
  have he : ⟪v, hg.toLp g⟫ = ∫ x, v x * g x ∂μ := by
    simpa using CDIS.inner_toLp_two (Lp.memLp v) hg
  have hprod := hv (InnerProductSpace.toDual ℝ _ (hg.toLp g))
  have swap (y : Lp ℝ 2 μ) : ⟪hg.toLp g, y⟫ = ⟪y, hg.toLp g⟫ := real_inner_comm _ _
  simp only [InnerProductSpace.toDual_apply_apply, swap] at hprod
  simpa only [CDIS.inner_toLp_two, he] using hprod

private lemma difference_bound {Y : Type} [NormedAddCommGroup Y] {f g : X → Y}
    {B : ℝ} (hf : Integrable (fun x => ‖f x‖ ^ 2) μ) (hg : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (hb : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ B) (hc : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ B) :
    (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ 4 * B := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2 + ‖g x‖ ^ 2) μ := hf.add hg
  have he (x) : ‖f x - g x‖ ^ 2 ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    linarith only [sq_nonneg (‖f x‖ - ‖g x‖)]
  apply (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg ‖f x - g x‖)
    (hi.const_mul 2) (ae_of_all _ he)).trans
  rw [integral_const_mul, integral_add hf hg]
  linarith only [hb, hc]

private lemma fourth_product {f g : X → ℝ} (hf : MemLp (fun x => f x ^ 2) 2 μ)
    (hg : MemLp (fun x => g x ^ 2) 2 μ) :
    (∫ x, f x ^ 2 * g x ^ 2 ∂μ) ≤ √(∫ x, f x ^ 4 ∂μ) * √(∫ x, g x ^ 4 ∂μ) := by
  have h := real_inner_le_norm (hf.toLp _) (hg.toLp _)
  rw [CDIS.inner_toLp_two] at h
  have hn {u : X → ℝ} (hu : MemLp (fun x => u x ^ 2) 2 μ) :
      ‖hu.toLp _‖ = √(∫ x, u x ^ 4 ∂μ) := by
    simpa only [← pow_mul, show 2 * 2 = 4 by rfl] using CDIS.norm_toLp_two hu
  rw [← hn hf, ← hn hg]
  exact h

end Weak

variable {n : ℕ} {M : EntropyModel n}

/-- `C¹` slices on the closure with the second moments of the field and of its derivative
both at most `B` on the domain. -/
@[expose] public def BoundedSlice (M : EntropyModel n) (B : ℝ) (f : E n → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (closure M.Ω) ∧ (∫ x in M.Ω, f x ^ 2) ≤ B ∧
    (∫ x in M.Ω, ‖fderivWithin ℝ f (closure M.Ω) x‖ ^ 2) ≤ B

private lemma fourth_cauchy (M : EntropyModel n) (hn : n ≤ 3) {f : ℕ → E n → ℝ} {B : ℝ}
    (hf : ∀ j, M.BoundedSlice B (f j)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto
      (fun p : ℕ × ℕ => ∫ x in M.Ω, (f (σ p.1) x - f (σ p.2) x) ^ 4) atTop (𝓝 0) := by
  have hmem (i) : MemLp (f i) 2 (volume.restrict M.Ω) := by
    have hc := (hf i).1.continuousOn
    exact (memLp_two_iff_integrable_sq ((hc.mono subset_closure).aestronglyMeasurable
      M.open_domain.measurableSet)).mpr (M.integrable_sq hc)
  obtain ⟨v, _, σ, hs, hv⟩ := weak_integrals hmem (B := B) (fun i => (hf i).2.1)
  refine ⟨σ, hs, ?_⟩
  let G (i : ℕ) := fderivWithin ℝ (f i) (closure M.Ω)
  have hG (i) : ContinuousOn (G i) (closure M.Ω) :=
    (hf i).1.continuousOn_fderivWithin M.domain.uniqueDiffOn_closure le_rfl
  have h₁ (i) : IntegrableOn (fun x => ‖f i x‖ ^ 2) M.Ω :=
    M.integrable_sq (hf i).1.continuousOn.norm
  have h₂ (i) : (∫ x in M.Ω, ‖f i x‖ ^ 2) ≤ B := by
    simpa only [Real.norm_eq_abs, sq_abs] using (hf i).2.1
  refine M.domain.fourth_tendsto hn (M := 4 * B)
    (u := fun p : ℕ × ℕ => fun x => f (σ p.1) x - f (σ p.2) x)
    (G := fun p : ℕ × ℕ => fun x => G (σ p.1) x - G (σ p.2) x)
    (fun _ => (hf _).1.continuousOn.sub (hf _).1.continuousOn)
    (fun _ => (hG _).sub (hG _))
    (fun _ _ hx => (M.hasFDerivAt_interior (hf _).1 hx).fun_sub
      (M.hasFDerivAt_interior (hf _).1 hx))
    ?_ ?_ ?_
  · intro p
    simpa only [Real.norm_eq_abs, sq_abs] using
      difference_bound (h₁ (σ p.1)) (h₁ (σ p.2)) (h₂ _) (h₂ _)
  · intro p
    exact difference_bound (M.integrable_sq (hG (σ p.1)).norm) (M.integrable_sq (hG (σ p.2)).norm)
      (hf _).2.2 (hf _).2.2
  intro K hK hcomp
  let χ := K.indicator (fun _ => (1 : ℝ))
  have hχ : MemLp χ 2 (volume.restrict M.Ω) := memLp_indicator_const _
    hcomp.measurableSet.nullMeasurableSet _ (.inr hcomp.measure_lt_top.ne)
  have he (g : E n → ℝ) : (∫ x in M.Ω, g x * χ x) = ∫ x in K, g x := by
    have hid : (fun x => g x * χ x) = K.indicator g := by
      funext x
      by_cases hx : x ∈ K <;> simp [χ, hx]
    rw [hid, integral_indicator hcomp.measurableSet, Measure.restrict_restrict_of_subset hK]
  have ht := hv χ hχ
  simp_rw [he] at ht
  have hi (i) := (hf i).1.continuousOn.mono (hK.trans subset_closure)
  have hte (i) := (hi i).integrableOn_compact (μ := volume) hcomp
  rw [← prod_atTop_atTop_eq]
  simp_rw [integral_sub (hte _) (hte _)]
  simpa only [Function.comp_def, sub_self] using
    (ht.comp (tendsto_fst (g := (atTop : Filter ℕ)))).sub
      (ht.comp (tendsto_snd (f := (atTop : Filter ℕ))))

private lemma square_cauchy (M : EntropyModel n) (hn : n ≤ 3) {f : ℕ → E n → ℝ} {B : ℝ}
    (hf : ∀ j, M.BoundedSlice B (f j))
    (ht : Tendsto (fun p : ℕ × ℕ => ∫ x in M.Ω, (f p.1 x - f p.2 x) ^ 4) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => ∫ x in M.Ω, (f p.1 x ^ 2 - f p.2 x ^ 2) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hc, h⟩ := M.domain.fourth_estimate hn
  have hb (i) : (∫ x in M.Ω, f i x ^ 4) ≤ C * (B ^ 2 + B ^ 2) := by
    have hi := (hf i).1
    apply (h hi.continuousOn (hi.continuousOn_fderivWithin M.domain.uniqueDiffOn_closure le_rfl)
      (fun _ hx => M.hasFDerivAt_interior hi hx)).trans
    exact mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (hf i).2.1 2)
      (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (hf i).2.2 2)) hc.le
  have hi (i) : IntegrableOn (fun x => f i x ^ 4) M.Ω :=
    (((hf i).1.continuousOn.pow 4).integrableOn_compact M.domain.2.2.2.1.isCompact_closure).mono_set
      subset_closure
  have hm {g : E n → ℝ} (hg : ContinuousOn g (closure M.Ω)) :
      MemLp (fun x => g x ^ 2) 2 (volume.restrict M.Ω) :=
    (memLp_two_iff_integrable_sq (((hg.pow 2).mono subset_closure).aestronglyMeasurable
      M.open_domain.measurableSet)).mpr (M.integrable_sq (hg.pow 2))
  let D := 16 * (C * (B ^ 2 + B ^ 2))
  have hsum (i j : ℕ) : (∫ x in M.Ω, (f i x + f j x) ^ 4) ≤ D := by
    have ha : IntegrableOn (fun x => f i x ^ 4 + f j x ^ 4) M.Ω := (hi i).add (hi j)
    apply (integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (ha.const_mul 8)
      (ae_of_all _ fun x => by
        simpa only [show (2 : ℝ) ^ (4 - 1 : ℕ) = 8 by norm_num] using
          (show Even 4 by decide).add_pow_le (a := f i x) (b := f j x))).trans
    rw [integral_const_mul, integral_add (hi i) (hi j)]
    unfold D
    linarith only [hb i, hb j]
  have hlim := ht.sqrt.mul_const (√D)
  rw [Real.sqrt_zero, zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  rintro ⟨i, j⟩
  simp only [sq_sub_sq, mul_pow]
  rw [mul_comm _ (√D)]
  apply (fourth_product (f := fun x => f i x + f j x) (g := fun x => f i x - f j x)
    (hm ((hf i).1.continuousOn.add (hf j).1.continuousOn))
    (hm ((hf i).1.continuousOn.sub (hf j).1.continuousOn))).trans
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hsum i j)) (Real.sqrt_nonneg _)

/-- In dimension at most three, a sequence of `C¹` slices with uniformly bounded second moments
of both values and derivatives has a subsequence whose squares converge strongly in `L²`. -/
public theorem square_subsequence (M : EntropyModel n) (hn : n ≤ 3) {f : ℕ → E n → ℝ} {B : ℝ}
    (hf : ∀ j, M.BoundedSlice B (f j)) :
    ∃ v : E n → ℝ, MemLp v 2 (volume.restrict M.Ω) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun i => ∫ x in M.Ω, (f (σ i) x ^ 2 - v x) ^ 2) atTop (𝓝 0) := by
  obtain ⟨σ, hs, h⟩ := fourth_cauchy M hn hf
  have ht := square_cauchy M hn (f := f ∘ σ) (fun i => hf (σ i)) h
  let g (j : ℕ) (x : E n) := f (σ j) x ^ 2
  have hg (j : ℕ) : MemLp (g j) 2 (volume.restrict M.Ω) := by
    have hc : ContinuousOn (g j) (closure M.Ω) := (hf (σ j)).1.continuousOn.pow 2
    exact (memLp_two_iff_integrable_sq ((hc.mono subset_closure).aestronglyMeasurable
      M.open_domain.measurableSet)).mpr (M.integrable_sq hc)
  let u (j : ℕ) := (hg j).toLp (g j)
  have he (i j : ℕ) : dist (u i) (u j) ^ 2 = ∫ x in M.Ω, (g i x - g j x) ^ 2 := by
    rw [dist_eq_norm]
    unfold u
    rw [← MemLp.toLp_sub, CDIS.norm_toLp_two, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    rfl
  have hc : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hd : Tendsto (fun p : ℕ × ℕ => dist (u p.1) (u p.2) ^ 2) atTop (𝓝 0) := by
      simp_rw [he]
      exact ht
    simpa only [Real.sqrt_sq (dist_nonneg), Real.sqrt_zero] using hd.sqrt
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, Lp.memLp v, σ, hs, ?_⟩
  have hl : Tendsto (fun j => ‖u j - v‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hv.sub (tendsto_const_nhds (x := v))).norm.pow 2
  have he' (i : ℕ) : ‖u i - v‖ ^ 2 = ∫ x in M.Ω, (g i x - v x) ^ 2 := by
    have hsub : u i - v = ((hg i).sub (Lp.memLp v)).toLp (g i - ⇑v) := by
      rw [MemLp.toLp_sub (hg i) (Lp.memLp v)]
      simp [u]
    rw [hsub, CDIS.norm_toLp_two, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    rfl
  simp_rw [he'] at hl
  exact hl

section Detection

open scoped ContDiff

/-- Smooth compactly supported tests with dense range in the domain's real `L²` space. -/
public structure Probes (M : EntropyModel n) where
  /-- The test functions. -/
  ψ : ℕ → E n → ℝ
  compact : ∀ i, HasCompactSupport (ψ i)
  smooth : ∀ i, ContDiff ℝ ∞ (ψ i)
  mem : ∀ i, MemLp (ψ i) 2 (volume.restrict M.Ω)
  dense : DenseRange (fun i => (mem i).toLp (ψ i))

/-- There is a countable dense family of smooth tests, by `Lp.dense_hasCompactSupport_contDiff`. -/
public theorem exists_probes (M : EntropyModel n) : Nonempty M.Probes := by
  let μ := volume.restrict M.Ω
  let S := {f : Lp ℝ 2 μ | ∃ g : E n → ℝ, f =ᵐ[μ] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hd : Dense S := Lp.dense_hasCompactSupport_contDiff (by norm_num)
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : Nonempty S := hd.nonempty.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq S
  choose ψ hψ hc hs using fun i => (u i).property
  have hm (i) : MemLp (ψ i) 2 μ := (Lp.memLp (u i).val).ae_eq (hψ i)
  refine ⟨⟨ψ, hc, hs, hm, ?_⟩⟩
  have he : (fun i => (hm i).toLp (ψ i)) = Subtype.val ∘ u := by
    funext i
    exact Lp.ext ((hm i).coeFn_toLp.trans (hψ i).symm)
  rw [he]
  exact hd.denseRange_val.comp hu continuous_subtype_val

private lemma probe_tendsto (P : M.Probes) {f : ℕ → E n → ℝ} {v : E n → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict M.Ω)) (hv : MemLp v 2 (volume.restrict M.Ω))
    (ht : Tendsto (fun i => ∫ x in M.Ω, (f i x - v x) ^ 2) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun i => ∫ x in M.Ω, f i x * P.ψ j x) atTop (𝓝 (∫ x in M.Ω, v x * P.ψ j x)) := by
  apply ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm hf
    (fun _ => P.mem j) hv (P.mem j) _ (by simp)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf v hv).mp
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_norm, ← MemLp.toLp_sub, CDIS.norm_toLp_two]
  simpa using ht.sqrt

private lemma probes_unique (P : M.Probes) {v w : E n → ℝ}
    (hv : MemLp v 2 (volume.restrict M.Ω)) (hw : MemLp w 2 (volume.restrict M.Ω))
    (he : ∀ j, (∫ x in M.Ω, v x * P.ψ j x) = ∫ x in M.Ω, w x * P.ψ j x) :
    v =ᵐ[volume.restrict M.Ω] w := by
  have h : (fun f => ⟪hv.toLp v, f⟫) = (fun f => ⟪hw.toLp w, f⟫) := by
    apply P.dense.equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)
    funext j
    simpa only [Function.comp_apply, id_eq, CDIS.inner_toLp_two] using he j
  exact (MemLp.toLp_eq_toLp_iff hv hw).mp (ext_inner_right ℝ fun f => congrFun h f)

private lemma limit_distance {f g : ℕ → E n → ℝ} {v w : E n → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict M.Ω))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict M.Ω)) (hv : MemLp v 2 (volume.restrict M.Ω))
    (hw : MemLp w 2 (volume.restrict M.Ω))
    (ht : Tendsto (fun i => ∫ x in M.Ω, (f i x - v x) ^ 2) atTop (𝓝 0))
    (hu : Tendsto (fun i => ∫ x in M.Ω, (g i x - w x) ^ 2) atTop (𝓝 0))
    (he : v =ᵐ[volume.restrict M.Ω] w) :
    Tendsto (fun i => ∫ x in M.Ω, |f i x - g i x|) atTop (𝓝 0) := by
  have h₁ : IsFiniteMeasure (volume.restrict M.Ω) :=
    isFiniteMeasure_restrict.mpr M.domain.2.2.2.1.measure_lt_top.ne
  have hone : MemLp (fun _ => (1 : ℝ)) 2 (volume.restrict M.Ω) := memLp_const 1
  let D := ‖hone.toLp _‖
  have hle {a b : E n → ℝ} (ha : MemLp a 2 (volume.restrict M.Ω))
      (hb : MemLp b 2 (volume.restrict M.Ω)) :
      (∫ x in M.Ω, |a x - b x|) ≤ √(∫ x in M.Ω, (a x - b x) ^ 2) * D := by
    have hab : MemLp (fun x => |a x - b x|) 2 (volume.restrict M.Ω) := (ha.sub hb).abs
    have h := real_inner_le_norm (hab.toLp _) (hone.toLp _)
    rw [CDIS.inner_toLp_two, CDIS.norm_toLp_two hab] at h
    simpa only [mul_one, sq_abs, D] using h
  have hl := (ht.sqrt.mul_const D).add (hu.sqrt.mul_const D)
  simp only [Real.sqrt_zero, zero_mul, add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun i => integral_nonneg fun x => abs_nonneg _) ?_
  intro i
  have hi (a b : E n → ℝ) (ha : MemLp a 2 (volume.restrict M.Ω))
      (hb : MemLp b 2 (volume.restrict M.Ω)) : IntegrableOn (fun x => |a x - b x|) M.Ω :=
    ((ha.sub hb).integrable (by norm_num)).abs
  apply le_trans _ (add_le_add (hle (hf i) hv) (hle (hg i) hw))
  rw [← integral_add (hi _ _ (hf i) hv) (hi _ _ (hg i) hw)]
  apply integral_mono_ae (hi _ _ (hf i) (hg i)) ((hi _ _ (hf i) hv).add (hi _ _ (hg i) hw))
  filter_upwards [he] with x hx
  simpa only [Pi.add_apply, Real.dist_eq, hx, abs_sub_comm (w x)] using
    dist_triangle (f i x) (w x) (g i x)

private lemma selected_slices (P : M.Probes) (hn : n ≤ 3) {B : ℝ} {f g : ℕ → E n → ℝ}
    (hf : ∀ i, M.BoundedSlice B (f i)) (hg : ∀ i, M.BoundedSlice B (g i))
    (he : ∀ j, Tendsto (fun i => (∫ x in M.Ω, f i x ^ 2 * P.ψ j x) -
      ∫ x in M.Ω, g i x ^ 2 * P.ψ j x) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun i => ∫ x in M.Ω, |f (σ i) x ^ 2 - g (σ i) x ^ 2|) atTop (𝓝 0) := by
  obtain ⟨v, hv, σ, hσ, hf'⟩ := M.square_subsequence hn hf
  obtain ⟨w, hw, τ, hτ, hg'⟩ := M.square_subsequence hn (f := g ∘ σ) (fun i => hg (σ i))
  have hm {u : E n → ℝ} (h : M.BoundedSlice B u) :
      MemLp (fun x => u x ^ 2) 2 (volume.restrict M.Ω) := by
    have hc : ContinuousOn (fun x => u x ^ 2) (closure M.Ω) := h.1.continuousOn.pow 2
    exact (memLp_two_iff_integrable_sq ((hc.mono subset_closure).aestronglyMeasurable
      M.open_domain.measurableSet)).mpr (M.integrable_sq hc)
  have ht := hf'.comp hτ.tendsto_atTop
  refine ⟨σ ∘ τ, hσ.comp hτ, limit_distance (M := M) (fun i => hm (hf (σ (τ i))))
    (fun i => hm (hg (σ (τ i)))) hv hw ht hg' ?_⟩
  apply probes_unique P hv hw
  intro j
  have hl := probe_tendsto P (fun i => hm (hf (σ (τ i)))) hv ht j
  have hr := probe_tendsto P (fun i => hm (hg (σ (τ i)))) hw hg' j
  exact sub_eq_zero.mp (tendsto_nhds_unique (hl.sub hr) ((he j).comp (hσ.comp hτ).tendsto_atTop))

/-- In dimension at most three, given a bound `B` on second moments of `C¹` slices and their
first derivatives, and any `ε > 0`, there is `N` such that closeness of the first `N` probe
integrals of their squares within `1/(N+1)` forces the squares to be within `ε` in `L¹`. -/
public theorem Probes.detect (P : M.Probes) (hn : n ≤ 3) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ f g : E n → ℝ, M.BoundedSlice B f → M.BoundedSlice B g →
      (∀ j < N, |(∫ x in M.Ω, f x ^ 2 * P.ψ j x) - ∫ x in M.Ω, g x ^ 2 * P.ψ j x| ≤
        1 / ((N : ℝ) + 1)) → (∫ x in M.Ω, |f x ^ 2 - g x ^ 2|) ≤ ε := by
  by_contra! h
  choose f g hf hg hclose hfar using h
  have he (j : ℕ) : Tendsto (fun i => (∫ x in M.Ω, f i x ^ 2 * P.ψ j x) -
      ∫ x in M.Ω, g i x ^ 2 * P.ψ j x) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_zero_right, Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_gt_atTop j] with i hi
    exact hclose i j hi
  obtain ⟨σ, _, ht⟩ := selected_slices P hn hf hg he
  obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact (hfar (σ i)).not_ge (le_of_lt hi)

end Detection

section Selection

-- For two ordered approximations, a rational time between two real times separates their
-- limit intervals. Only countably many disjoint intervals can have nonempty interior.
private lemma ordered_limits {f g : ℕ → ℝ → ℝ}
    (hfg : ∀ i t, f i t ≤ g i t)
    (hsep : ∀ s t : ℝ, s < t → ∀ᶠ i in atTop, g i s ≤ f i t)
    (hb : ∀ t, ∃ B : ℝ, ∀ i, -B ≤ f i t ∧ g i t ≤ B)
    (hq : ∀ q : ℚ, ∃ l : ℝ, Tendsto (fun i => g i q) atTop (𝓝 l)) :
    ∀ᵐ t : ℝ, ∃ l : ℝ, Tendsto (fun i => f i t) atTop (𝓝 l) ∧
      Tendsto (fun i => g i t) atTop (𝓝 l) := by
  let F := fun t => liminf (fun i => f i t) atTop
  let G := fun t => limsup (fun i => g i t) atTop
  have hlu (t) : IsBoundedUnder (· ≤ ·) atTop (fun i => g i t) := by
    obtain ⟨B, hB⟩ := hb t
    exact isBoundedUnder_of_eventually_le (Eventually.of_forall fun i => (hB i).2)
  have hll (t) : IsBoundedUnder (· ≥ ·) atTop (fun i => f i t) := by
    obtain ⟨B, hB⟩ := hb t
    exact isBoundedUnder_of_eventually_ge (Eventually.of_forall fun i => (hB i).1)
  have hlow (t) : IsBoundedUnder (· ≥ ·) atTop (fun i => g i t) := by
    obtain ⟨B, hB⟩ := hb t
    exact isBoundedUnder_of_eventually_ge (Eventually.of_forall fun i => (hB i).1.trans (hfg i t))
  have hhigh (t) : IsBoundedUnder (· ≤ ·) atTop (fun i => f i t) := by
    obtain ⟨B, hB⟩ := hb t
    exact isBoundedUnder_of_eventually_le (Eventually.of_forall fun i => (hfg i t).trans (hB i).2)
  have hlt {s t : ℝ} (hst : s < t) : G s ≤ F t := by
    obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
    obtain ⟨a, ha⟩ := hq q
    have h₁ : G s ≤ a := by
      rw [← ha.limsup_eq]
      exact limsup_le_limsup ((hsep s q hsq).mono fun i hi => hi.trans (hfg i q))
        (hlow s).isCoboundedUnder_le (hlu _)
    apply h₁.trans
    rw [← ha.liminf_eq]
    exact liminf_le_liminf (hsep q t hqt) (hlow _) (hhigh t).isCoboundedUnder_ge
  have hcount : {t | F t < G t}.Countable := by
    have hd : {t | F t < G t}.PairwiseDisjoint (fun t => Ioo (F t) (G t)) := by
      intro s _ t _ hst
      apply Set.disjoint_left.mpr
      intro x hx hy
      rcases hst.lt_or_gt with h | h
      · exact (hlt h).not_gt (hy.1.trans hx.2)
      · exact (hlt h).not_gt (hx.1.trans hy.2)
    apply hd.countable_of_nonempty_interior
    intro t ht
    rw [isOpen_Ioo.interior_eq]
    exact nonempty_Ioo.mpr ht
  have hae : ∀ᵐ t : ℝ, G t ≤ F t := by
    rw [ae_iff]
    simpa only [not_le] using hcount.measure_zero volume
  filter_upwards [hae] with t ht
  have he : ∀ᶠ i in atTop, f i t ≤ g i t := Eventually.of_forall fun i => hfg i t
  refine ⟨F t, tendsto_of_le_liminf_of_limsup_le le_rfl ?_ (hhigh t) (hll t),
    tendsto_of_le_liminf_of_limsup_le ?_ ht (hlu t) (hlow t)⟩
  · exact (limsup_le_limsup he (hll t).isCoboundedUnder_le (hlu t)).trans ht
  · exact liminf_le_liminf he (hll t) (hlu t).isCoboundedUnder_ge

private lemma ordered_subsequence {ι : Type} [Countable ι] {f g : ι → ℕ → ℝ → ℝ}
    (hfg : ∀ j i t, f j i t ≤ g j i t)
    (hsep : ∀ j (s t : ℝ), s < t → ∀ᶠ i in atTop, g j i s ≤ f j i t)
    (hb : ∀ j t, ∃ B : ℝ, ∀ i, -B ≤ f j i t ∧ g j i t ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t : ℝ, ∀ j, ∃ l : ℝ,
      Tendsto (fun i => f j (σ i) t) atTop (𝓝 l) ∧
      Tendsto (fun i => g j (σ i) t) atTop (𝓝 l) := by
  choose B hB using hb
  let S (p : ι × ℚ) := Icc (-B p.1 p.2) (B p.1 p.2)
  let u (i : ℕ) (p : ι × ℚ) := g p.1 i p.2
  have hc : IsCompact {v : ι × ℚ → ℝ | ∀ p, v p ∈ S p} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hu (i) : u i ∈ {v : ι × ℚ → ℝ | ∀ p, v p ∈ S p} := fun p =>
    ⟨(hB _ _ i).1.trans (hfg _ _ _), (hB _ _ i).2⟩
  obtain ⟨v, _, σ, hσ, hv⟩ := hc.tendsto_subseq hu
  refine ⟨σ, hσ, ae_all_iff.mpr ?_⟩
  intro j
  apply ordered_limits (f := fun i => f j (σ i)) (g := fun i => g j (σ i))
  · exact fun _ _ => hfg _ _ _
  · exact fun s t hst => hσ.tendsto_atTop.eventually (hsep j s t hst)
  · exact fun t => ⟨B j t, fun _ => hB _ _ _⟩
  · exact fun q => ⟨v (j, q), tendsto_pi_nhds.mp hv (j, q)⟩

private def variation (a : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, |a (k + 1) - a k|

private lemma variation_mono (a : ℕ → ℝ) (b : Bool) :
    Monotone (fun j => variation a j + if b then a j else 0) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold variation
  rw [Finset.sum_range_succ]
  split <;> linarith only [neg_le_abs (a (j + 1) - a j), abs_nonneg (a (j + 1) - a j)]

private lemma variation_bound (a : ℕ → ℝ) (j : ℕ) : |a j| ≤ |a 0| + variation a j := by
  unfold variation
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, abs_sub_abs_le_abs_sub (a (j + 1)) (a j)]

private lemma lag_order {h : ℕ → ℝ} (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᶠ i in atTop, ⌊s / h i⌋₊ + 1 ≤ ⌊t / h i⌋₊ := by
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hst))] with i hi
  apply Nat.le_floor
  rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ (hp i)]
  have hu := (le_div_iff₀ (hp i)).mp (Nat.floor_le (div_nonneg hs (hp i).le))
  change h i < t - s at hi
  linarith only [hu, hi]

/-- For a countable family of scalar grid paths with positive step sizes tending to zero,
assume that for each path label and each positive time, the initial absolute value plus the
variation through the next grid point is bounded uniformly over the approximations. One
subsequence makes both the left and the right values converge to the same limit, for all labels
at almost every positive time. -/
public theorem select_grid_moments {ι : Type} [Countable ι] {h : ℕ → ℝ}
    (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0)) {a : ι → ℕ → ℕ → ℝ}
    (hb : ∀ j (T : ℝ), 0 < T → ∃ B : ℝ, ∀ i,
      |a j i 0| + (∑ k ∈ Finset.range (⌊T / h i⌋₊ + 1), |a j i (k + 1) - a j i k|) ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ j, ∃ l : ℝ,
      Tendsto (fun i => a j (σ i) ⌊t / h (σ i)⌋₊) atTop (𝓝 l) ∧
      Tendsto (fun i => a j (σ i) (⌊t / h (σ i)⌋₊ + 1)) atTop (𝓝 l) := by
  let u (p : ι × Bool) (i k : ℕ) := variation (a p.1 i) k + if p.2 then a p.1 i k else 0
  let f (p : ι × Bool) (i : ℕ) (t : ℝ) := if 0 < t then u p i ⌊t / h i⌋₊ else u p i 0
  let g (p : ι × Bool) (i : ℕ) (t : ℝ) := if 0 < t then u p i (⌊t / h i⌋₊ + 1) else u p i 0
  have hmon (p i) : Monotone (u p i) := variation_mono _ _
  have hfg (p i t) : f p i t ≤ g p i t := by
    unfold f g
    split
    · exact hmon p i (Nat.le_succ _)
    · exact le_rfl
  have hsep (p) (s t : ℝ) (hst : s < t) : ∀ᶠ i in atTop, g p i s ≤ f p i t := by
    by_cases hs : 0 < s
    · filter_upwards [lag_order hp ht hs.le hst] with i hi
      simpa only [f, g, ite_eq_left hs, ite_eq_left (hs.trans hst)] using hmon p i hi
    refine Eventually.of_forall fun i => ?_
    unfold g f
    rw [ite_eq_right hs]
    split
    · exact hmon p i (Nat.zero_le _)
    · exact le_rfl
  have hbound (p : ι × Bool) (t : ℝ) : ∃ B : ℝ, ∀ i, -B ≤ f p i t ∧ g p i t ≤ B := by
    obtain ⟨B, hB⟩ := hb p.1 (max 1 t) (lt_of_lt_of_le one_pos (le_max_left _ _))
    refine ⟨2 * B, fun i => ?_⟩
    let N := ⌊max 1 t / h i⌋₊ + 1
    have hb' : |a p.1 i 0| + variation (a p.1 i) N ≤ B := hB i
    have h₀ : 0 ≤ variation (a p.1 i) N := by unfold variation; positivity
    have huv : - (2 * B) ≤ u p i 0 ∧ u p i N ≤ 2 * B := by
      have hv := variation_bound (a p.1 i) N
      have hv₀ : variation (a p.1 i) 0 = 0 := by simp [variation]
      unfold u
      rw [hv₀]
      split <;> constructor <;> linarith [abs_nonneg (a p.1 i 0),
        neg_le_abs (a p.1 i 0), le_abs_self (a p.1 i N)]
    unfold f g
    split
    · exact ⟨huv.1.trans (hmon p i (Nat.zero_le _)),
        (hmon p i (Nat.succ_le_succ (Nat.floor_mono
          (div_le_div_of_nonneg_right (le_max_right _ _) (hp i).le)))).trans huv.2⟩
    · exact ⟨huv.1, (hmon p i (Nat.zero_le _)).trans huv.2⟩
  obtain ⟨σ, hσ, hlim⟩ := ordered_subsequence hfg hsep hbound
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hlim] with t ht' hlim'
  intro j
  obtain ⟨l, hl, hr⟩ := hlim' (j, true)
  obtain ⟨m, hm, hn⟩ := hlim' (j, false)
  have ht₀ : 0 < t := ht'
  refine ⟨l - m, ?_, ?_⟩
  · simpa [f, ht₀, u] using hl.sub hm
  · simpa [g, ht₀, u] using hr.sub hn

end Selection

section Cylinder

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]

private lemma controlled_integrals {T B : ℝ} (hB : 0 < B) {d r : ι → ℝ → ℝ}
    (hd : ∀ i, IntegrableOn (d i) (Ioo 0 T)) (hr : ∀ i, IntegrableOn (r i) (Ioo 0 T))
    (hbound : ∀ i, ∀ t ∈ Ioo 0 T, d i t ∈ Icc 0 B ∧ 0 ≤ r i t)
    (hcost : ∀ i, (∫ t in Ioo 0 T, r i t) ≤ B)
    (hsmall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ R : ℝ, ∀ ε > 0,
      ∀ᶠ i in l, r i t ≤ R → d i t ≤ ε) :
    Tendsto (fun i => ∫ t in Ioo 0 T, d i t) l (𝓝 0) := by
  have hd₀ (i) : 0 ≤ ∫ t in Ioo 0 T, d i t :=
    setIntegral_nonneg measurableSet_Ioo (fun t ht => (hbound i t ht).1.1)
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (hd₀ i), ?_⟩
  intro a ha
  let b := a / 2 / B
  have hb : 0 < b := by unfold b; positivity
  have hba : b * B = a / 2 := div_mul_cancel₀ _ hB.ne'
  let D (i : ι) (t : ℝ) := max (d i t - b * r i t) 0
  have hi (i) : IntegrableOn (D i) (Ioo 0 T) :=
    ((hd i).sub ((hr i).const_mul b)).sup (integrable_zero _ _ _)
  have hle (i) (t) (ht : t ∈ Ioo 0 T) : D i t ≤ B :=
    max_le ((sub_le_self _ (mul_nonneg hb.le (hbound i t ht).2)).trans (hbound i t ht).1.2) hB.le
  have ht : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Tendsto (fun i => D i t) l (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsmall] with t ht h
    refine tendsto_order.mpr ⟨fun c hc => Eventually.of_forall fun _ =>
      hc.trans_le (le_max_right _ _), ?_⟩
    intro c hc
    filter_upwards [h (B / b) (c / 2) (half_pos hc)] with i h'
    apply max_lt _ hc
    rcases le_or_gt (r i t) (B / b) with h₁ | h₁
    · exact ((sub_le_self _ (mul_nonneg hb.le (hbound i t ht).2)).trans (h' h₁)).trans_lt
        (half_lt_self hc)
    · linarith only [(div_lt_iff₀ hb).mp h₁, (hbound i t ht).1.2, hc]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioo 0 T)) (F := D) (f := fun _ => (0 : ℝ)) (fun _ => B)
    (Eventually.of_forall fun i => (hi i).aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      (Real.norm_of_nonneg (show 0 ≤ D i t from le_max_right _ _)).trans_le (hle i t ht))
    (integrableOn_const measure_Ioo_lt_top.ne) ht
  rw [integral_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos ha))] with i hi'
  have hsum : IntegrableOn (fun t => D i t + b * r i t) (Ioo 0 T) :=
    (hi i).add ((hr i).const_mul b)
  have h := integral_mono (hd i) hsum (fun t => sub_le_iff_le_add.mp (le_max_left _ _))
  rw [integral_add (hi i) ((hr i).const_mul b), integral_const_mul] at h
  change (∫ t in Ioo 0 T, D i t) < a / 2 at hi'
  linarith only [h, hi', mul_le_mul_of_nonneg_left (hcost i) hb.le, hba]

omit [l.IsCountablyGenerated] in
private lemma detect_at_time (P : M.Probes) (hn : n ≤ 3) {f g : ι → E n → ℝ}
    {r : ι → ℝ} (hf : ∀ i, M.BoundedSlice (r i) (f i)) (hg : ∀ i, M.BoundedSlice (r i) (g i))
    (he : ∀ j, Tendsto (fun i => (∫ x in M.Ω, f i x ^ 2 * P.ψ j x) -
      ∫ x in M.Ω, g i x ^ 2 * P.ψ j x) l (𝓝 0)) :
    ∀ R : ℝ, ∀ ε > 0, ∀ᶠ i in l, r i ≤ R → (∫ x in M.Ω, |f i x ^ 2 - g i x ^ 2|) ≤ ε := by
  intro R ε hε
  obtain ⟨N, hN⟩ := P.detect hn R hε
  have hall : ∀ᶠ i in l, ∀ j ∈ Finset.range N, |(∫ x in M.Ω, f i x ^ 2 * P.ψ j x) -
      ∫ x in M.Ω, g i x ^ 2 * P.ψ j x| ≤ 1 / ((N : ℝ) + 1) := by
    apply (Finset.range N).eventually_all.mpr
    intro j _
    have h := (he j).abs
    rw [abs_zero] at h
    exact (h.eventually (gt_mem_nhds (show 0 < 1 / ((N : ℝ) + 1) by positivity))).mono
      fun _ h => le_of_lt h
  filter_upwards [hall] with i hi hr
  exact hN _ _ ⟨(hf i).1, (hf i).2.1.trans hr, (hf i).2.2.trans hr⟩
    ⟨(hg i).1, (hg i).2.1.trans hr, (hg i).2.2.trans hr⟩
    (fun j hj => hi j (Finset.mem_range.mpr hj))

/-- If pairs of `C¹` slices have uniformly bounded second moments and the spatial bounds of
`BoundedSlice` have uniformly bounded time integrals on `(0,T)`, then convergence to zero of the
probe differences of their squares at almost every time implies convergence to zero of the
integral of the absolute difference of squares over the cylinder. Here the dimension is at most
three, the filter is countably generated, and both squared fields are integrable on the cylinder. -/
public theorem Probes.cylinder (P : M.Probes) (hn : n ≤ 3) {T B : ℝ} (hB : 0 < B)
    {f g : ι → E n → ℝ → ℝ} {r : ι → ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (fun p : E n × ℝ => f i p.1 p.2 ^ 2) (M.Ω ×ˢ Ioo 0 T))
    (hg : ∀ i, IntegrableOn (fun p : E n × ℝ => g i p.1 p.2 ^ 2) (M.Ω ×ˢ Ioo 0 T))
    (hr : ∀ i, IntegrableOn (r i) (Ioo 0 T)) (hb : ∀ i, (∫ t in Ioo 0 T, r i t) ≤ B)
    (h : ∀ i, ∀ t ∈ Ioo 0 T, M.BoundedSlice (r i t) (fun x => f i x t) ∧
      M.BoundedSlice (r i t) (fun x => g i x t) ∧ (∫ x in M.Ω, f i x t ^ 2) ≤ B ∧
      (∫ x in M.Ω, g i x t ^ 2) ≤ B)
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j, Tendsto (fun i =>
      (∫ x in M.Ω, f i x t ^ 2 * P.ψ j x) - ∫ x in M.Ω, g i x t ^ 2 * P.ψ j x) l (𝓝 0)) :
    Tendsto (fun i => ∫ p in M.Ω ×ˢ Ioo 0 T, |f i p.1 p.2 ^ 2 - g i p.1 p.2 ^ 2|) l (𝓝 0) := by
  let F := fun i (p : E n × ℝ) => |f i p.1 p.2 ^ 2 - g i p.1 p.2 ^ 2|
  let d := fun i t => ∫ x in M.Ω, F i (x, t)
  have hi (i) : Integrable (F i) ((volume.restrict M.Ω).prod (volume.restrict (Ioo 0 T))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hf i).sub (hg i)).abs
  have hd (i) : IntegrableOn (d i) (Ioo 0 T) := (hi i).integral_prod_right
  have hdist (i) : (∫ p in M.Ω ×ˢ Ioo 0 T, F i p) = ∫ t in Ioo 0 T, d i t := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm _ (hi i)
  change Tendsto (fun i => ∫ p in M.Ω ×ˢ Ioo 0 T, F i p) l (𝓝 0)
  simp_rw [hdist]
  apply controlled_integrals (B := 2 * B) (by positivity) hd hr _
    (fun i => (hb i).trans (by linarith))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, he] with t ht htest
    exact detect_at_time P hn (f := fun i x => f i x t) (g := fun i x => g i x t)
      (fun i => (h i t ht).1) (fun i => (h i t ht).2.1) htest
  intro i t ht
  obtain ⟨hs, hu, hv, hw⟩ := h i t ht
  have hr₀ := (show 0 ≤ ∫ x in M.Ω, f i x t ^ 2 from integral_nonneg fun _ => sq_nonneg _).trans
    hs.2.1
  refine ⟨⟨integral_nonneg fun _ => abs_nonneg _, ?_⟩, hr₀⟩
  have hfg : IntegrableOn (fun x => f i x t ^ 2 + g i x t ^ 2) M.Ω :=
    (M.integrable_sq hs.1.continuousOn).add (M.integrable_sq hu.1.continuousOn)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hfg ?_).trans
  · rw [integral_add (M.integrable_sq hs.1.continuousOn) (M.integrable_sq hu.1.continuousOn)]
    linarith only [hv, hw]
  · apply ae_of_all
    intro x
    change |f i x t ^ 2 - g i x t ^ 2| ≤ f i x t ^ 2 + g i x t ^ 2
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (g i x t), sq_nonneg (f i x t)]

private lemma l1_distance {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ x, |f x - g x| ∂μ := by
  rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [(hf.sub hg).coeFn_toL1] with x hx
  rw [hx, Pi.sub_apply, Real.norm_eq_abs]

/-- On any measure space, an `L¹`-Cauchy sequence of real representatives converges to an
integrable representative, by completeness of `Lp ℝ 1 μ`. -/
public theorem integral_limit {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}
    (hf : ∀ i, Integrable (f i) μ)
    (hc : Tendsto (fun p : ℕ × ℕ => ∫ x, |f p.1 x - f p.2 x| ∂μ) atTop (𝓝 0)) :
    ∃ u : X → ℝ, Integrable u μ ∧ Tendsto (fun i => ∫ x, |f i x - u x| ∂μ) atTop (𝓝 0) := by
  let v := fun i => (hf i).toL1 (f i)
  have hv : CauchySeq v := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa only [v, l1_distance] using hc
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨u, L1.integrable_coeFn u, ?_⟩
  have he : (L1.integrable_coeFn u).toL1 u = u := Lp.ext (Integrable.coeFn_toL1 _)
  simp_rw [← l1_distance (hf _) (L1.integrable_coeFn u), he]
  exact tendsto_iff_dist_tendsto_zero.mp hu

end Cylinder

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel
