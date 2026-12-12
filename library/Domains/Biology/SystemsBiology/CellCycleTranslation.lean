/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.PoissonMRNACellCycle
public import MathlibExt.Probability.Distributions.CompoundCountLaw
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The joint mRNA and protein transition before replication

A transcript of age `t` and lifetime `L` contributes the pair `(1{L>t}, Z)`, where conditional
on `L`, the number of translations `Z` is Poisson with mean `k min(t,L)`. The old transcripts
use age `t`; conditional on the number of newly transcribed molecules, their ages are uniform
on `[0,t]`. Existing proteins are carried forward without degradation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal unitInterval ProbabilityTheory

namespace SystemsBiology.ReplicatingCellCycle

/-- Given nonnegative age `t`, lifetime `l`, and translation rate `k ≥ 0`, return the survivor
indicator `1{t<l}` and an independent Poisson draw conditional on the lifetime, of mean
`k min(t,max(l,0))`. The extension at negative `l` has zero translation time.

Sources: derived from the independent degradation and translation clocks of Cloez et al.,
*Probabilistic and Piecewise Deterministic models in Biology*, §4.1, arXiv:1706.09163v1. -/
noncomputable def translationMark (k : ℝ≥0) : Kernel (ℝ≥0 × ℝ) (ℕ × ℕ) where
  toFun v := if (v.1 : ℝ) < v.2 then
    (poissonMeasure (k * min v.1 v.2.toNNReal)).map (Prod.mk 1)
    else (poissonMeasure (k * min v.1 v.2.toNNReal)).map (Prod.mk 0)
  measurable' := by
    have h : Measurable (fun v : ℝ≥0 × ℝ => poissonMeasure (k * min v.1 v.2.toNNReal)) :=
      measurable_poissonMeasure.comp (by fun_prop)
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_snd)
      ((Measure.measurable_map _ (measurable_prodMk_left)).comp h)
      ((Measure.measurable_map _ (measurable_prodMk_left)).comp h)

/-- For every nonnegative translation rate, the marked output at every age and lifetime is a
probability distribution on the two counts.

Sources: normalization of the Poisson law and its measurable pushforwards. -/
instance (k : ℝ≥0) : IsMarkovKernel (translationMark k) := by
  constructor
  intro v
  change IsProbabilityMeasure (if _ then _ else _)
  split <;> infer_instance

/-- For a cycle with degradation rate `σ > 0` and translation rate `k ≥ 0`, the packet from one
mRNA of age `t ≥ 0` is obtained by first drawing its lifetime `L ~ Exp(σ)` and then drawing
the joint survivor and translation counts from `translationMark k (t,L)`.

Sources: Cloez et al., §4.1, arXiv:1706.09163v1; the independent-molecule construction is
derived here from its reaction clocks. -/
noncomputable def transcriptKernel (c : SystemsBiology.ReplicatingCellCycle) (k : ℝ≥0) :
    Kernel ℝ≥0 (ℕ × ℕ) :=
  translationMark k ∘ₖ (Kernel.id ×ₖ Kernel.const ℝ≥0 (expMeasure c.degradation))

/-- The single-transcript packet is a probability kernel at every age because degradation
has strictly positive rate and the conditional translation count is Poisson.

Sources: normalization of exponential and Poisson laws. -/
instance (c : SystemsBiology.ReplicatingCellCycle) (k : ℝ≥0) :
    IsMarkovKernel (transcriptKernel c k) := by
  let := isProbabilityMeasure_expMeasure
    (by exact_mod_cast c.degradation_pos : 0 < (c.degradation : ℝ))
  unfold transcriptKernel
  infer_instance

/-- The age-averaged packet from one immigrant at age `t ≥ 0`, for `σ > 0` and translation
rate `k ≥ 0`: apply the transcript kernel at age `tU`, with `U` uniform on the unit interval.
This definition also works at `t=0`.

Sources: uniform arrival times conditional on the count of a homogeneous Poisson process;
Cloez et al., §4.1, arXiv:1706.09163v1. -/
noncomputable def immigrantMarkLaw (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) :
    Measure (ℕ × ℕ) :=
  c.transcriptKernel k ∘ₘ (volume : Measure I).map (fun u : I => t * unitInterval.toNNReal u)

/-- The immigrant mark law at any nonnegative observation time and translation rate is a
probability measure for a cycle with positive degradation rate.

Sources: composition of a probability law with a Markov kernel. -/
instance (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) :
    IsProbabilityMeasure (c.immigrantMarkLaw k t) := by
  unfold immigrantMarkLaw
  infer_instance

/-- Count-sum kernel: conditional on `n : ℕ`, return the sum of `n` independent packets of
count-pair law `μ`; for zero packets return `(0,0)`.

Sources: compound sums of independent marks, derived here. -/
noncomputable def packetSumKernel (μ : Measure (ℕ × ℕ)) : Kernel ℕ (ℕ × ℕ) :=
  Kernel.ofFunOfCountable μ.convPow

/-- For probability packet law `μ`, sums of any number of independent packets give a Markov
kernel, including the empty sum.

Sources: normalization of finite convolution powers. -/
instance (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ] : IsMarkovKernel (packetSumKernel μ) :=
  ⟨fun n => Measure.isProbabilityMeasure_convPow (ν := μ) n⟩

/-- The pre-replication transition from a deterministic birth state `(m,p)` over duration
`t ≥ 0`, for nonnegative transcription `λ`, translation `k` and positive degradation `σ`.
Carry `p` proteins forward, add the independent packets of the `m` starting transcripts, then
add the packets of a Poisson(`λt`) number of independently uniform-age immigrants.

Sources: independent-molecule construction from the reaction clocks in Cloez et al., §4.1,
arXiv:1706.09163v1. -/
noncomputable def translationKernel (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) :
    Kernel (ℕ × ℕ) (ℕ × ℕ) := Kernel.ofFunOfCountable fun z =>
  Measure.dirac (0, z.2) ∗ (c.transcriptKernel k t).convPow z.1 ∗
    (packetSumKernel (c.immigrantMarkLaw k t) ∘ₘ poissonMeasure (c.transcription * t))

/-- For every duration and nonnegative translation rate, the transition from every birth state
is a probability law, including zero transcription and zero initial counts.

Sources: the independent convolution and mixture construction above. -/
instance (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) :
    IsMarkovKernel (translationKernel c k t) := by
  constructor
  intro z
  let := Measure.isProbabilityMeasure_convPow (ν := c.transcriptKernel k t) z.1
  change IsProbabilityMeasure (Measure.dirac (0, z.2) ∗ (c.transcriptKernel k t).convPow z.1 ∗
    (packetSumKernel (c.immigrantMarkLaw k t) ∘ₘ poissonMeasure (c.transcription * t)))
  infer_instance

/-- Given a joint newborn count law `B`, the joint law at time `t ≥ 0` is its mixture of
`translationKernel` transitions. For `0 ≤ t < R` this is the one-copy phase of the cell cycle;
using it at later times instead continues the one-copy transcription rate without replication.

Sources: Cloez et al., §4.1, arXiv:1706.09163v1; conditional marked-molecule construction
derived here. -/
noncomputable def translationLaw (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0)
    (B : Measure (ℕ × ℕ)) : Measure (ℕ × ℕ) := c.translationKernel k t ∘ₘ B

/-- A joint newborn probability law gives a joint count probability law after the translation
transition for every nonnegative duration and translation rate.

Sources: normalization of Markov kernel composition. -/
instance (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) (B : Measure (ℕ × ℕ))
    [IsProbabilityMeasure B] : IsProbabilityMeasure (c.translationLaw k t B) := by
  unfold translationLaw
  infer_instance

/-- At time zero the joint independent-molecule construction returns the entire input newborn
law, including arbitrary dependence between the mRNA and protein counts. No moment assumptions
are needed. The degradation rate is positive and transcription and translation rates nonnegative.

Sources: initial condition of the reaction model in Cloez et al., §4.1, arXiv:1706.09163v1. -/
theorem translationLaw_zero (c : SystemsBiology.ReplicatingCellCycle) (k : ℝ≥0)
    (B : Measure (ℕ × ℕ)) : c.translationLaw k 0 B = B := by
  have hg : 0 < (c.degradation : ℝ) := by exact_mod_cast c.degradation_pos
  let := isProbabilityMeasure_expMeasure hg
  have h0 : expMeasure c.degradation (Iic 0) = 0 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq hg]; simp
  have hpos : ∀ᵐ l ∂expMeasure c.degradation, 0 < l := by
    rw [ae_iff]; simpa only [not_lt, Set.Iic] using h0
  have hT : c.transcriptKernel k 0 = Measure.dirac (1,0) := by
    rw [transcriptKernel, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.bind_map measurable_prodMk_left.aemeasurable
        (translationMark k).aemeasurable]
    have he : (fun l : ℝ => translationMark k (0,l)) =ᵐ[expMeasure c.degradation]
        (fun _ => Measure.dirac (1,0)) := by
      filter_upwards [hpos] with l hl
      change (if _ then _ else _) = _
      simp [hl, poissonMeasure_zero]
    rw [Measure.bind_congr_right he]
    ext1 s hs
    simp
  have hI : packetSumKernel (c.immigrantMarkLaw k 0) ∘ₘ poissonMeasure 0 = Measure.dirac 0 := by
    rw [poissonMeasure_zero]
    exact Measure.dirac_bind (packetSumKernel (c.immigrantMarkLaw k 0)).measurable 0
  have hK (z : ℕ × ℕ) : c.translationKernel k 0 z = Measure.dirac z := by
    change Measure.dirac (0, z.2) ∗ (c.transcriptKernel k 0).convPow z.1 ∗
      (packetSumKernel (c.immigrantMarkLaw k 0) ∘ₘ poissonMeasure (c.transcription * 0)) = _
    rw [mul_zero, hI, hT, Measure.convPow_dirac, Measure.conv_dirac_zero, Measure.dirac_conv_dirac]
    congr 1; ext <;> simp
  change B.bind (c.translationKernel k 0) = B
  rw [Measure.bind_congr_right (ae_of_all B hK), Measure.bind_dirac]

private def projection (a b : ℝ) : (ℕ × ℕ) →+ ℝ where
  toFun z := a * z.1 + b * z.2
  map_zero' := by simp
  map_add' u v := by simp [mul_add]; ring

private theorem exponential_split {g : ℝ} (hg : 0 < g) (t : ℝ≥0) (y : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    let F := fun l : ℝ => if (t : ℝ) < l then y else f (min t l.toNNReal : ℝ≥0)
    Integrable F (expMeasure g) ∧
      (∫ l, F l ∂expMeasure g) = exp (-(g * t)) * y +
        ∫ r in 0..(t : ℝ), g * exp (-(g * r)) * f r := by
  intro F
  let := isProbabilityMeasure_expMeasure hg
  have h0 : expMeasure g (Iic 0) = 0 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq hg]; simp
  have hpos : ∀ᵐ l ∂expMeasure g, 0 < l := by
    rw [ae_iff]; simpa only [not_lt, Set.Iic] using h0
  have he : F =ᵐ[expMeasure g] (Ioi (t : ℝ)).indicator (fun _ => y) +
      (Ioc (0 : ℝ) t).indicator f := by
    filter_upwards [hpos] with l hl
    by_cases h : (t : ℝ) < l
    · simp [F, h, Set.indicator, not_le_of_gt h]
    · have hle : l.toNNReal ≤ t := by
        change (l.toNNReal : ℝ) ≤ t
        rwa [Real.coe_toNNReal _ hl.le, ← not_lt]
      dsimp only [F]
      rw [ite_eq_right h, min_eq_right hle, Real.coe_toNNReal _ hl.le]
      simp [Set.indicator, hl, h, not_lt.mp h]
  have h₁ := (integrable_const (μ := expMeasure g) y).indicator (measurableSet_Ioi (a := (t : ℝ)))
  have h₂ : Integrable ((Ioc (0 : ℝ) t).indicator f) (expMeasure g) :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  refine ⟨(h₁.add h₂).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add' h₁ h₂, integral_indicator_const _ measurableSet_Ioi,
    integral_indicator measurableSet_Ioc, smul_eq_mul]
  erw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2)]
  have hq : (expMeasure g).real (Ioi (t : ℝ)) = exp (-(g * t)) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      cdf_expMeasure_eq hg]
    simp
  rw [hq]
  congr 1
  change (∫ r in Ioc (0 : ℝ) t, f r ∂volume.withDensity (exponentialPDF g)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (show Measurable (exponentialPDF g) from ENNReal.measurable_ofReal.comp
      (measurable_exponentialPDFReal g)) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f
    measurableSet_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change (exponentialPDF g r).toReal • f r = _
  rw [exponentialPDF_of_nonneg hr.1.le, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private noncomputable def packetMean (g k a b t : ℝ) : ℝ :=
  exp (-(g * t)) * (a + b * (k * t)) + ∫ r in 0..t, g * exp (-(g * r)) * (b * (k * r))

private noncomputable def packetRaw (g k a b t : ℝ) : ℝ :=
  exp (-(g * t)) * (b ^ 2 * (k * t) + (a + b * (k * t)) ^ 2) +
    ∫ r in 0..t, g * exp (-(g * r)) * (b ^ 2 * (k * r) + (b * (k * r)) ^ 2)

private theorem poisson_stats (r : ℝ≥0) :
    HasCountMoments (poissonMeasure r) (fun n => (n : ℝ)) r r :=
  ⟨(memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure r),
    integral_natCast_poissonMeasure r, integral_natCast_sq_poissonMeasure r⟩

private theorem mark_stats (k t : ℝ≥0) (l a b : ℝ) :
    let rate := k * min t l.toNNReal
    let m := (if (t : ℝ) < l then a else 0) + b * rate
    HasCountMoments (translationMark k (t, l)) (projection a b) m (b ^ 2 * rate) := by
  intro rate m
  by_cases h : (t : ℝ) < l
  · change HasCountMoments (if _ then _ else _) _ _ _
    rw [ite_eq_left h]
    apply HasCountMoments.image (measurable_prodMk_left) (measurable_of_countable _)
    simpa [projection, m, h, add_comm, Function.comp_def] using (poisson_stats rate).affine b a
  · change HasCountMoments (if _ then _ else _) _ _ _
    rw [ite_eq_right h]
    apply HasCountMoments.image (measurable_prodMk_left) (measurable_of_countable _)
    simpa [projection, m, h, Function.comp_def] using (poisson_stats rate).affine b 0

private theorem transcript_stats (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) (a b : ℝ) :
    let m := packetMean c.degradation k a b t
    HasCountMoments (c.transcriptKernel k t) (projection a b) m
      (packetRaw c.degradation k a b t - m ^ 2) := by
  intro m
  have hg : 0 < (c.degradation : ℝ) := by exact_mod_cast c.degradation_pos
  let := isProbabilityMeasure_expMeasure hg
  let L := expMeasure c.degradation
  let K := (translationMark k).comap (Prod.mk t) measurable_prodMk_left
  have hK : c.transcriptKernel k t = K ∘ₘ L := by
    rw [transcriptKernel, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.bind_map measurable_prodMk_left.aemeasurable
        (translationMark k).aemeasurable]
    rfl
  rw [hK]
  let r (l : ℝ) : ℝ := (k : ℝ) * (min t l.toNNReal : ℝ≥0)
  let M (l : ℝ) := (if (t : ℝ) < l then a else 0) + b * r l
  let V (l : ℝ) := b ^ 2 * r l
  have hs (l : ℝ) : HasCountMoments (K l) (projection a b) (M l) (V l) := mark_stats k t l a b
  have eq₁ (l : ℝ) : M l = if (t : ℝ) < l then a + b * (k * t : ℝ)
      else b * ((k : ℝ) * (min t l.toNNReal : ℝ≥0)) := by
    by_cases h : (t : ℝ) < l
    · have hle : t ≤ l.toNNReal := by
        change (t : ℝ) ≤ (l.toNNReal : ℝ); rw [Real.coe_toNNReal _ (t.2.trans h.le)]; exact h.le
      simp only [M, r, ite_eq_left h, min_eq_left hle]
    · simp [M, r, h]
  have eq₂ (l : ℝ) : V l + M l ^ 2 = if (t : ℝ) < l then
      b ^ 2 * (k * t : ℝ) + (a + b * (k * t : ℝ)) ^ 2 else
      b ^ 2 * ((k : ℝ) * (min t l.toNNReal : ℝ≥0)) +
        (b * ((k : ℝ) * (min t l.toNNReal : ℝ≥0))) ^ 2 := by
    rw [eq₁]
    by_cases h : (t : ℝ) < l
    · have hle : t ≤ l.toNNReal := by
        change (t : ℝ) ≤ (l.toNNReal : ℝ); rw [Real.coe_toNNReal _ (t.2.trans h.le)]; exact h.le
      simp only [V, r, ite_eq_left h, min_eq_left hle]
    · simp [V, r, h]
  have hm := exponential_split hg t (a + b * ((k : ℝ) * t)) (fun r => b * (k * r)) (by fun_prop)
  have hv := exponential_split hg t (b ^ 2 * ((k : ℝ) * t) + (a + b * ((k : ℝ) * t)) ^ 2)
    (fun r => b ^ 2 * (k * r) + (b * (k * r)) ^ 2) (by fun_prop)
  apply HasCountMoments.mixture L K (measurable_of_countable _) hs
  · simpa only [eq₂] using hv.1
  · simpa only [eq₁, L, m, packetMean] using hm.2
  · simpa only [eq₂, L, sub_add_cancel, packetRaw] using hv.2

private theorem cont_primitive {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => ∫ r in 0..t, f r) :=
  continuous_iff_continuousAt.2 fun t => (hf.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

private theorem cont_packetMean (g k a b : ℝ) : Continuous (packetMean g k a b) := by
  unfold packetMean
  exact (by fun_prop : Continuous (fun t : ℝ => exp (-(g * t)) * (a + b * (k * t)))).add
    (cont_primitive (by fun_prop))

private theorem cont_packetRaw (g k a b : ℝ) : Continuous (packetRaw g k a b) := by
  unfold packetRaw
  apply Continuous.add (by fun_prop) (cont_primitive (by fun_prop))

private noncomputable def ageAvg (t : ℝ≥0) (f : ℝ → ℝ) : ℝ := ∫ u : I, f (t * (u : ℝ))

private theorem scale_ageAvg (t : ℝ≥0) (f : ℝ → ℝ) :
    (t : ℝ) * ageAvg t f = ∫ r in 0..(t : ℝ), f r := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hA : ageAvg t f = ∫ r in (0 : ℝ)..1, f (t * r) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
      (fun r : ℝ => f ((t : ℝ) * r))
  rw [hA, intervalIntegral.integral_comp_mul_left f ht']
  simp [smul_eq_mul, ht']

private theorem immigrant_stats (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) (a b : ℝ) :
    let A := packetMean c.degradation k a b
    let R := packetRaw c.degradation k a b
    HasCountMoments (c.immigrantMarkLaw k t) (projection a b) (ageAvg t A)
      (ageAvg t R - (ageAvg t A) ^ 2) := by
  intro A R
  let T (u : I) := t * unitInterval.toNNReal u
  have hT : Measurable T := by dsimp [T]; fun_prop
  let K := (c.transcriptKernel k).comap T hT
  have he : c.immigrantMarkLaw k t = K ∘ₘ (volume : Measure I) := by
    change ((volume : Measure I).map T).bind (c.transcriptKernel k) = _
    rw [Measure.bind_map hT.aemeasurable (c.transcriptKernel k).aemeasurable]; rfl
  rw [he]
  have h (u : I) : HasCountMoments (K u) (projection a b) (A (T u)) (R (T u) - (A (T u)) ^ 2) :=
    transcript_stats c k (T u) a b
  apply HasCountMoments.mixture (volume : Measure I) K (measurable_of_countable _) h
  · simp only [sub_add_cancel]
    have hc : Continuous (fun u : I => R (T u)) :=
      (cont_packetRaw _ _ a b).comp (by dsimp [T]; fun_prop)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · rfl
  · simp only [sub_add_cancel]; rfl

private theorem compound_stats (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ] (r : ℝ≥0)
    (f : (ℕ × ℕ) →+ ℝ) {a v : ℝ} (h : HasCountMoments μ f a v) :
    HasCountMoments (packetSumKernel μ ∘ₘ poissonMeasure r) f (r * a) (r * (v + a ^ 2)) := by
  let K := packetSumKernel μ
  have hc (n : ℕ) : HasCountMoments (K n) f ((n : ℝ) * a) ((n : ℝ) * v) :=
    h.convPow f (measurable_of_countable _) n
  have hm : HasCountMoments (poissonMeasure r) (fun n : ℕ => (n : ℝ) * a) (r * a) (a ^ 2 * r) := by
    simpa only [add_zero, mul_comm a] using (poisson_stats r).affine a 0
  have hh := HasCountMoments.totalVariance (poissonMeasure r) K (measurable_of_countable _) hc hm
    ((integrable_natCast_poissonMeasure r).mul_const v)
    (show (∫ n, (n : ℝ) * v ∂poissonMeasure r) = r * v by
      rw [integral_mul_const, integral_natCast_poissonMeasure])
  convert hh using 1; ring

private abbrev M₁ : ℕ × ℕ → ℝ := fun z => (z.1 : ℝ)
private abbrev P₁ : ℕ × ℕ → ℝ := fun z => (z.2 : ℝ)

private theorem joint_stats (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0)
    (B : Measure (ℕ × ℕ)) [IsProbabilityMeasure B] (hM : MemLp M₁ 2 B) (hP : MemLp P₁ 2 B)
    (a b : ℝ) :
    let A := packetMean c.degradation k a b
    let R := packetRaw c.degradation k a b
    let x := B[M₁]
    let y := B[P₁]
    HasCountMoments (c.translationLaw k t B) (projection a b)
      (b * y + x * A t + c.transcription * (∫ r in 0..(t : ℝ), A r))
      (variance (projection (A t) b) B + x * (R t - (A t) ^ 2) +
        c.transcription * (∫ r in 0..(t : ℝ), R r)) := by
  intro A R x y
  let N := c.transcription * t
  let u := (N : ℝ) * ageAvg t A
  let w := (N : ℝ) * ageAvg t R
  have Ai : u = c.transcription * (∫ r in 0..(t : ℝ), A r) := by
    change (c.transcription : ℝ) * (t : ℝ) * _ = _
    rw [mul_assoc, scale_ageAvg t A]
  have Ri : w = c.transcription * (∫ r in 0..(t : ℝ), R r) := by
    change (c.transcription : ℝ) * (t : ℝ) * _ = _
    rw [mul_assoc, scale_ageAvg t R]
  let f := projection a b
  have hi : HasCountMoments
      (packetSumKernel (c.immigrantMarkLaw k t) ∘ₘ poissonMeasure N) f u w := by
    simpa only [sub_add_cancel] using compound_stats _ N f (immigrant_stats c k t a b)
  let m (z : ℕ × ℕ) := b * P₁ z + (M₁ z * A t + u)
  let v (z : ℕ × ℕ) := M₁ z * (R t - (A t) ^ 2) + w
  have hc (z : ℕ × ℕ) : HasCountMoments (c.translationKernel k t z) f (m z) (v z) := by
    have hd : HasCountMoments (Measure.dirac (0, z.2)) f (b * P₁ z) 0 := by
      refine ⟨memLp_dirac (by simp), ?_, ?_⟩ <;> simp [f, projection, P₁]
    have hf : Measurable f := measurable_of_countable _
    let := Measure.isProbabilityMeasure_convPow (ν := c.transcriptKernel k t) z.1
    have hOld := (transcript_stats c k t a b).convPow f hf z.1
    have hh := hd.convolution f hf (hOld.convolution f hf hi)
    simp only [zero_add] at hh
    exact hh
  let G := projection (A t) b
  have hG : MemLp G 2 B := (hM.const_mul (A t)).add (hP.const_mul b)
  have hE : B[G] = A t * x + b * y := by
    change (∫ z, A t * M₁ z + b * P₁ z ∂B) = _
    rw [integral_add ((hM.integrable one_le_two).const_mul _)
      ((hP.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const_mul]
  have hm : HasCountMoments B m (b * y + x * A t + u) (variance G B) := by
    have hh := (HasCountMoments.of_mem hG).affine 1 u
    rw [hE] at hh
    convert hh using 1
    · funext z; dsimp [m, G, projection, M₁, P₁]; ring
    · ring
    · ring
  have hv : Integrable v B := ((hM.integrable one_le_two).mul_const _).add (integrable_const _)
  have hEV : B[v] = x * (R t - (A t) ^ 2) + w := by
    rw [show v = fun z => M₁ z * (R t - (A t) ^ 2) + w from rfl,
      integral_add ((hM.integrable one_le_two).mul_const _) (integrable_const _),
      integral_mul_const, integral_const]; simp [x]
  have hh := HasCountMoments.totalVariance B (c.translationKernel k t) (measurable_of_countable _)
    hc hm hv hEV
  rw [Ai, Ri] at hh
  simp only [add_assoc] at hh ⊢
  exact hh

private noncomputable def surv (g t : ℝ) := exp (-(g * t))
private noncomputable def d₁ (g t : ℝ) := (1 - surv g t) / g
private noncomputable def d₂ (g t : ℝ) := (d₁ g t - t * surv g t) / g
private noncomputable def d₃ (g t : ℝ) := (2 * d₂ g t - t ^ 2 * surv g t) / g
private noncomputable def i₁ (g t : ℝ) := (t - d₁ g t) / g
private noncomputable def i₂ (g t : ℝ) := (i₁ g t - d₂ g t) / g

private theorem dsurv (g t : ℝ) : HasDerivAt (surv g) (-g * surv g t) t := by
  change HasDerivAt (fun u : ℝ => exp (-(g * u))) _ t
  refine (((hasDerivAt_id t).const_mul g).neg.exp).congr_deriv ?_
  simp only [Pi.neg_apply, id_eq, surv]; ring

private theorem dd₁ {g : ℝ} (hg : g ≠ 0) (t : ℝ) : HasDerivAt (d₁ g) (surv g t) t := by
  refine (((dsurv g t).const_sub 1).div_const g).congr_deriv ?_; field_simp

private theorem dd₂ {g : ℝ} (hg : g ≠ 0) (t : ℝ) : HasDerivAt (d₂ g) (t * surv g t) t := by
  refine (((dd₁ hg t).sub ((hasDerivAt_id t).mul (dsurv g t))).div_const g).congr_deriv ?_
  simp only [id_eq]; field_simp; ring

private theorem dd₃ {g : ℝ} (hg : g ≠ 0) (t : ℝ) : HasDerivAt (d₃ g) (t ^ 2 * surv g t) t := by
  refine ((((dd₂ hg t).const_mul 2).sub (((hasDerivAt_id t).pow 2).mul (dsurv g t))).div_const g
    ).congr_deriv ?_
  simp only [id_eq, Pi.pow_apply]; norm_num; field_simp; ring

private theorem di₁ {g : ℝ} (hg : g ≠ 0) (t : ℝ) : HasDerivAt (i₁ g) (d₁ g t) t := by
  refine (((hasDerivAt_id t).sub (dd₁ hg t)).div_const g).congr_deriv rfl

private theorem di₂ {g : ℝ} (hg : g ≠ 0) (t : ℝ) : HasDerivAt (i₂ g) (d₂ g t) t := by
  exact (((di₁ hg t).sub (dd₂ hg t)).div_const g).congr_deriv rfl

private theorem primitive {F f : ℝ → ℝ} (h : ∀ r, HasDerivAt F (f r) r) (hc : Continuous f)
    (h0 : F 0 = 0) (t : ℝ) : (∫ r in 0..t, f r) = F t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r) (hc.intervalIntegrable _ _),
    h0, sub_zero]

private noncomputable def Smean (g k a b t : ℝ) := a * surv g t + b * k * d₁ g t
private noncomputable def Sraw (g k a b t : ℝ) :=
  a ^ 2 * surv g t + 2 * a * b * k * (t * surv g t) +
  b ^ 2 * (k * d₁ g t + 2 * k ^ 2 * d₂ g t)
private noncomputable def Imean (g k a b t : ℝ) := a * d₁ g t + b * k * i₁ g t
private noncomputable def Iraw (g k a b t : ℝ) := a ^ 2 * d₁ g t + 2 * a * b * k * d₂ g t +
  b ^ 2 * (k * i₁ g t + 2 * k ^ 2 * i₂ g t)

private theorem packet_mean_eq {g : ℝ} (hg : g ≠ 0) (k a b t : ℝ) :
    packetMean g k a b t = Smean g k a b t := by
  have h := primitive (F := fun r => (g * b * k) * d₂ g r)
    (f := fun r => g * exp (-(g * r)) * (b * (k * r))) (fun r => by
      refine ((dd₂ hg r).const_mul _).congr_deriv ?_; dsimp [surv]; ring)
    (by fun_prop) (by simp [d₂, d₁, surv]) t
  rw [packetMean, h, Smean, d₂]
  change surv g t * _ + _ * ((d₁ g t - t * surv g t) / g) = _
  field_simp; ring

private theorem packet_raw_eq {g : ℝ} (hg : g ≠ 0) (k a b t : ℝ) :
    packetRaw g k a b t = Sraw g k a b t := by
  have h := primitive (F := fun r => (g * b ^ 2 * k) * d₂ g r + (g * b ^ 2 * k ^ 2) * d₃ g r)
    (f := fun r => g * exp (-(g * r)) * (b ^ 2 * (k * r) + (b * (k * r)) ^ 2)) (fun r => by
      refine (((dd₂ hg r).const_mul _).add ((dd₃ hg r).const_mul _)).congr_deriv ?_
      dsimp [surv]; ring) (by fun_prop) (by simp [d₃, d₂, d₁, surv]) t
  rw [packetRaw, h, Sraw, d₃, d₂]
  dsimp only [surv]; field_simp; ring

private theorem integral_packet_mean {g : ℝ} (hg : g ≠ 0) (k a b t : ℝ) :
    (∫ r in 0..t, packetMean g k a b r) = Imean g k a b t := by
  apply primitive _ (cont_packetMean _ _ _ _) (by simp [Imean, i₁, d₁, surv])
  intro r
  rw [packet_mean_eq hg, Smean]
  exact ((dd₁ hg r).const_mul a).add ((di₁ hg r).const_mul _)

private theorem integral_packet_raw {g : ℝ} (hg : g ≠ 0) (k a b t : ℝ) :
    (∫ r in 0..t, packetRaw g k a b r) = Iraw g k a b t := by
  apply primitive _ (cont_packetRaw _ _ _ _) (by simp [Iraw, i₂, i₁, d₂, d₁, surv])
  intro r
  rw [packet_raw_eq hg, Sraw]
  exact (((dd₁ hg r).const_mul (a ^ 2)).add ((dd₂ hg r).const_mul _)).add
    ((((di₁ hg r).const_mul k).add ((di₂ hg r).const_mul _)).const_mul (b ^ 2))

private noncomputable def mx (g L x t : ℝ) := x * surv g t + L * d₁ g t
private noncomputable def py (g L k x y t : ℝ) := y + k * (x * d₁ g t + L * i₁ g t)
private noncomputable def cp (g L k x C t : ℝ) := C * surv g t + k * (x * t * surv g t + L * d₂ g t)
private noncomputable def vp (g L k x C V t : ℝ) := V + 2 * k * d₁ g t * C +
  k * (x * d₁ g t + L * i₁ g t) + 2 * k ^ 2 * (x * d₂ g t + L * i₂ g t)

private theorem projected (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0)
    (B : Measure (ℕ × ℕ)) [IsProbabilityMeasure B] (hM : MemLp M₁ 2 B) (hP : MemLp P₁ 2 B)
    (hVar : variance M₁ B = B[M₁]) (a b : ℝ) :
    let g := (c.degradation : ℝ)
    let L := (c.transcription : ℝ)
    let x := B[M₁]
    let y := B[P₁]
    let C := covariance M₁ P₁ B
    let V := variance P₁ B
    HasCountMoments (c.translationLaw k t B) (projection a b)
      (a * mx g L x t + b * py g L k x y t)
      (a ^ 2 * mx g L x t + 2 * a * b * cp g L k x C t + b ^ 2 * vp g L k x C V t) := by
  intro g L x y C V
  have hg : (c.degradation : ℝ) ≠ 0 := by exact_mod_cast c.degradation_pos.ne'
  have hG (A : ℝ) : variance (projection A b) B = A ^ 2 * x + 2 * A * b * C + b ^ 2 * V := by
    change variance ((fun z => A * M₁ z) + fun z => b * P₁ z) B = _
    rw [variance_add (hM.const_mul _) (hP.const_mul _), variance_const_mul, variance_const_mul,
      covariance_const_mul_left, covariance_const_mul_right, hVar]
    dsimp only [x, C, V]; ring
  have hh := joint_stats c k t B hM hP a b
  dsimp only at hh
  rw [integral_packet_mean hg, integral_packet_raw hg, hG] at hh
  simp only [packet_mean_eq hg, packet_raw_eq hg] at hh
  convert hh using 1 <;>
    dsimp only [g, L, x, y, C, V, mx, py, cp, vp, Smean, Sraw, Imean, Iraw] <;> ring

private theorem read_projections (J : Measure (ℕ × ℕ)) [IsProbabilityMeasure J] (m p C V : ℝ)
    (h : ∀ a b : ℝ, HasCountMoments J (projection a b) (a * m + b * p)
      (a ^ 2 * m + 2 * a * b * C + b ^ 2 * V)) :
    MemLp M₁ 2 J ∧ MemLp P₁ 2 J ∧ J[M₁] = m ∧ J[P₁] = p ∧ J[M₁ ^ 2] = m + m ^ 2 ∧
      J[P₁ ^ 2] = V + p ^ 2 ∧ J[M₁ * P₁] = C + m * p := by
  have hm : HasCountMoments J M₁ m m := by simpa [projection, M₁] using h 1 0
  have hp : HasCountMoments J P₁ p V := by simpa [projection, P₁] using h 0 1
  have hv : variance (M₁ + P₁) J = m + 2 * C + V := by
    simpa [projection, M₁, P₁, Pi.add_def] using (h 1 1).variance_eq
  rw [variance_add hm.mem hp.mem, hm.variance_eq, hp.variance_eq,
    covariance_eq_sub hm.mem hp.mem, hm.mean_eq, hp.mean_eq] at hv
  exact ⟨hm.mem, hp.mem, hm.mean_eq, hp.mean_eq, hm.second_eq, hp.second_eq, by linarith⟩

private theorem dmx {g : ℝ} (hg : g ≠ 0) (L x t : ℝ) :
    HasDerivAt (mx g L x) (L - g * mx g L x t) t := by
  refine (((dsurv g t).const_mul x).add ((dd₁ hg t).const_mul L)).congr_deriv ?_
  dsimp [mx, d₁]; field_simp; ring

private theorem dpy {g : ℝ} (hg : g ≠ 0) (L k x y t : ℝ) :
    HasDerivAt (py g L k x y) (k * mx g L x t) t := by
  exact (((((dd₁ hg t).const_mul x).add ((di₁ hg t).const_mul L)).const_mul k).const_add y)

private theorem dcp {g : ℝ} (hg : g ≠ 0) (L k x C t : ℝ) :
    HasDerivAt (cp g L k x C) (k * mx g L x t - g * cp g L k x C t) t := by
  refine (((dsurv g t).const_mul C).add (((((hasDerivAt_id t).const_mul x).mul (dsurv g t)).add
    ((dd₂ hg t).const_mul L)).const_mul k)).congr_deriv ?_
  simp only [id_eq, mx, cp, d₂]; field_simp; ring

private theorem dvp {g : ℝ} (hg : g ≠ 0) (L k x C V t : ℝ) :
    HasDerivAt (vp g L k x C V) (k * mx g L x t + 2 * k * cp g L k x C t) t := by
  refine (((((((dd₁ hg t).const_mul (2 * k)).mul_const C).const_add V).add
    ((((dd₁ hg t).const_mul x).add ((di₁ hg t).const_mul L)).const_mul k)).add
    ((((dd₂ hg t).const_mul x).add ((di₂ hg t).const_mul L)).const_mul (2 * k ^ 2)))).congr_deriv ?_
  simp only [mx, cp]; ring

private theorem birth_moments (c : SystemsBiology.ReplicatingCellCycle) (B : Measure (ℕ × ℕ))
    [IsProbabilityMeasure B] (hB : c.daughterLaw (B.map Prod.fst) = B.map Prod.fst) :
    MemLp M₁ 2 B ∧ B[M₁] = c.mrnaMean 0 ∧ variance M₁ B = B[M₁] := by
  obtain ⟨hn, hL⟩ := c.invariant_birth_mrna (B.map Prod.fst) hB
  have hOld : HasCountMoments (B.map Prod.fst) (fun n : ℕ => (n : ℝ))
      (c.mrnaMean 0) (c.mrnaMean 0) := by
    rw [hL]; simpa [Real.coe_toNNReal _ hn] using poisson_stats (c.mrnaMean 0).toNNReal
  have hm : MemLp M₁ 2 B := hOld.mem.comp_of_map measurable_fst.aemeasurable
  have h (f : ℕ → ℝ) : (∫ z, f z.1 ∂B) = (B.map Prod.fst)[f] :=
    (integral_map measurable_fst.aemeasurable measurable_from_nat.aestronglyMeasurable).symm
  have hmean : B[M₁] = c.mrnaMean 0 := (h _).trans hOld.mean_eq
  refine ⟨hm, hmean, ?_⟩
  rw [variance_eq_sub hm, hmean]
  change (∫ z, M₁ z ^ 2 ∂B) - _ = _
  rw [h (fun n => (n : ℝ) ^ 2), hOld.second_eq, add_sub_cancel_right]

local notation "MC" => (fun z : ℕ × ℕ => ((Prod.fst z : ℕ) : ℝ))
local notation "PC" => (fun z : ℕ × ℕ => ((Prod.snd z : ℕ) : ℝ))

/-- **Protein moments of the explicit pre-replication joint law.** Let `λ,k ≥ 0`, `σ > 0`,
`0 < R < D`, and `0 ≤ s < R`. Let the joint newborn probability law `B` have an invariant mRNA
marginal under binomial division and a square-integrable newborn protein count. The joint count
law `J(t)` is obtained by exponential degradation marks, Poisson translations over each
transcript's actual lifetime, and independent uniform-age immigrants from Poisson transcription.
Then the protein count is square integrable throughout `[0,s]` and the expectations of `P`, `MP`
and `P²` obey the three reaction-generator equations there (one-sided at the endpoints).
Writing `b=λ/σ`, `x₀=E[M₀]`, `q=exp(-σs)` and `d=(1-q)/σ`, its protein mean gain is
`H=k(bs+(x₀-b)d)`. Its variance gain is `H+2k(Cov(M₀,P₀)d+k[b(s-d)/σ+(x₀-b)(d-sq)/σ])`.
No generator or positive-time moment condition is assumed. A birth second moment is necessary:
pre-replication proteins do not degrade.

Sources: Cloez et al., *Probabilistic and Piecewise Deterministic models in Biology*, §4.1,
Propositions 4.1–4.2, arXiv:1706.09163v1. Both terms of the mean gain and all variance
coefficients here are derived from the marked-molecule transition. -/
theorem joint_translation_before_replication (c : SystemsBiology.ReplicatingCellCycle) (k : ℝ≥0)
    (B : Measure (ℕ × ℕ)) [IsProbabilityMeasure B]
    (hB : c.daughterLaw (B.map Prod.fst) = B.map Prod.fst) (hP : MemLp PC 2 B)
    (s : Ico (0 : ℝ≥0) c.replication) :
    let tₛ : ℝ := (s.1 : ℝ)
    let J := fun t : ℝ => c.translationLaw k t.toNNReal B
    let b := (c.transcription : ℝ) / c.degradation
    let q := exp (-(tₛ * c.degradation))
    let d := (1 - q) / c.degradation
    let x₀ := c.mrnaMean 0
    let gain := (k : ℝ) * (b * tₛ + (x₀ - b) * d)
    (∀ t ∈ Icc 0 tₛ, MemLp PC 2 (J t)) ∧
      (∀ f ∈ ({PC, MC * PC, PC ^ 2} : Set (ℕ × ℕ → ℝ)), ∀ t ∈ Icc 0 tₛ,
        HasDerivWithinAt (fun u => (J u)[f]) ((J t)[c.translationGenerator k f]) (Icc 0 tₛ) t) ∧
      (J tₛ)[PC] = B[PC] + gain ∧
        variance PC (J tₛ) = variance PC B + gain + 2 * (k : ℝ) * (cov[MC, PC; B] * d +
          k * (b * (tₛ - d) / c.degradation + (x₀ - b) * (d - tₛ * q) / c.degradation)) := by
  intro T J b q d x₀ gain
  obtain ⟨hM, hx, hvar⟩ := birth_moments c B hB
  let g := (c.degradation : ℝ)
  let L := (c.transcription : ℝ)
  let x := B[M₁]
  let y := B[P₁]
  let C := covariance M₁ P₁ B
  let V := variance P₁ B
  let m := mx g L x
  let p := py g L k x y
  let z := cp g L k x C
  let v := vp g L k x C V
  have hg : g ≠ 0 := by dsimp [g]; exact_mod_cast c.degradation_pos.ne'
  have vals (t : ℝ) (ht : t ∈ Icc 0 T) :=
    read_projections (J t) (m t) (p t) (z t) (v t) (fun a b => by
      have hh := projected c k t.toNNReal B hM hP hvar a b
      dsimp only at hh
      simpa only [Real.coe_toNNReal _ ht.1] using hh)
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : (J t)[PC] = p t := (vals t ht).2.2.2.1
  have hmp (t : ℝ) (ht : t ∈ Icc 0 T) : (J t)[MC * PC] = z t + m t * p t :=
    (vals t ht).2.2.2.2.2.2
  have hpp (t : ℝ) (ht : t ∈ Icc 0 T) : (J t)[PC ^ 2] = v t + (p t) ^ 2 :=
    (vals t ht).2.2.2.2.2.1
  have htend : T ∈ Icc 0 T := right_mem_Icc.mpr s.1.2
  refine ⟨fun t ht => (vals t ht).2.1, ?_, ?_, ?_⟩
  · intro f hf t ht
    obtain ⟨hM₂, hP₂, hm, _, hmm, _, _⟩ := vals t ht
    obtain ⟨G₁, G₂, G₃⟩ := c.translationGenerator_integrals k (J t) hM₂ hP₂
    have dm := dmx hg L x t
    have dp := dpy hg L k x y t
    have dz := dcp hg L k x C t
    have dv := dvp hg L k x C V t
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · refine (dp.hasDerivWithinAt.congr (fun u hu => hp u hu) (hp t ht)).congr_deriv ?_
      rw [G₁, hm]
    · refine ((dz.add (dm.mul dp)).hasDerivWithinAt.congr (fun u hu => hmp u hu)
        (hmp t ht)).congr_deriv ?_
      rw [G₂, hp t ht, hmp t ht, hmm]
      change (k * m t - g * z t) + ((L - g * m t) * p t + m t * (k * m t)) =
        L * p t - g * (z t + m t * p t) + k * (m t + (m t) ^ 2)
      ring
    · refine ((dv.add (dp.pow 2)).hasDerivWithinAt.congr (fun u hu => hpp u hu)
        (hpp t ht)).congr_deriv ?_
      rw [G₃, hmp t ht, hm]
      change k * m t + 2 * (k : ℝ) * z t + _ = (k : ℝ) * (2 * (z t + m t * p t) + m t)
      norm_num [p]; ring
  · rw [hp T htend]
    change y + (k : ℝ) * (x * d₁ g T + L * i₁ g T) = y + _
    dsimp only [gain, b, d, q, i₁, d₁, surv, x₀, g, L, x]
    rw [hx, mul_comm (c.degradation : ℝ) T]
    ring
  · rw [variance_eq_sub (vals T htend).2.1, hpp T htend, hp T htend, add_sub_cancel_right]
    change vp g L k x C V T = V + gain + _
    dsimp only [vp, gain, b, d, q, i₂, i₁, d₂, d₁, surv, x₀, g, L, x, C]
    rw [hx, mul_comm (c.degradation : ℝ) T]
    ring

end SystemsBiology.ReplicatingCellCycle
