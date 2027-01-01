/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.PoissonCounts
import Domains.Biology.PopulationGenetics.Haldane
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Probability.Independence.Integration

/-!
# The Laplace functional from finite Poisson counts

For a random measure supported on `(0, ∞)` with σ-finite intensity there, independent Poisson
counts on disjoint sets of finite intensity determine its mean measure. Under a probability law
they also determine the Laplace functional for nonnegative measurable tests integrable against
the intensity, whether or not the intensity has finite total mass.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open Filter MeasureTheory ProbabilityTheory Set Real Topology
open scoped ENNReal NNReal

variable {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} {W : Θ → Measure ℝ} {ν : Measure ℝ}

private abbrev posSet := Ioi (0 : ℝ)
private noncomputable abbrev intPos (ν : Measure ℝ) := ν.restrict posSet

private theorem count_restrict (h : PoissonCountsOn Q W ν (Ioi 0)) (s : Set ℝ) :
    (fun x => W x (s ∩ posSet)) =ᵐ[Q] (fun x => W x s) := by
  filter_upwards [h.2.2.1] with x hx
  have hh : ∀ᵐ r ∂W x, r ∈ posSet := mem_ae_iff.mpr hx
  exact measure_congr (hh.mono fun r hr => by simp [hr])

private theorem count_law (h : PoissonCountsOn Q W ν (Ioi 0)) {s : Set ℝ} (hs : MeasurableSet s)
    (hf : intPos ν s < ⊤) : HasLaw (fun x => W x s)
      ((poissonMeasure (intPos ν s).toNNReal).map (fun j : ℕ => (j : ℝ≥0∞))) Q := by
  rw [intPos, Measure.restrict_apply hs] at hf ⊢
  exact (h.2.2.2.1 (s ∩ posSet) (hs.inter measurableSet_Ioi) inter_subset_right hf).congr
    (count_restrict h s).symm

private theorem count_indep (h : PoissonCountsOn Q W ν (Ioi 0)) {ι : Type*} [Finite ι]
    (C : ι → Set ℝ) (hC : ∀ i, MeasurableSet (C i)) (hfin : ∀ i, intPos ν (C i) < ⊤)
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) : iIndepFun (fun i x => W x (C i)) Q := by
  let instFin : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let D (j : Fin (Fintype.card ι)) := C (e.symm j) ∩ posSet
  have hi := h.2.2.2.2 _ D (fun j => ⟨(hC _).inter measurableSet_Ioi, inter_subset_right,
    by simpa only [D, intPos, Measure.restrict_apply (hC _)] using hfin (e.symm j)⟩)
    (fun i j hij => (hd (e.symm.injective.ne hij)).mono inter_subset_left inter_subset_left)
  apply (hi.precomp e.injective).congr
  intro i
  simpa only [D, Equiv.symm_apply_apply] using count_restrict h (C i)

private theorem count_mean (h : PoissonCountsOn Q W ν (Ioi 0)) {s : Set ℝ} (hs : MeasurableSet s)
    (hf : intPos ν s < ⊤) : (∫⁻ x, W x s ∂Q) = intPos ν s := by
  let r := (intPos ν s).toNNReal
  have hl := (count_law h hs hf).lintegral_comp (f := id) measurable_id.aemeasurable
  refine hl.trans ?_
  rw [lintegral_map (f := id) measurable_id (g := fun j : ℕ => (j : ℝ≥0∞)) measurable_from_nat]
  change (∫⁻ j : ℕ, (j : ℝ≥0∞) ∂poissonMeasure r) = intPos ν s
  have he := ofReal_integral_eq_lintegral_ofReal (integrable_natCast_poissonMeasure r)
    (ae_of_all _ (fun j : ℕ => Nat.cast_nonneg (α := ℝ) j))
  rw [integral_natCast_poissonMeasure] at he
  simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, r, ENNReal.coe_toNNReal hf.ne]
    using he.symm

/-- The mean of a supplied Poisson family measure is its intensity on the positive half-line,
including on sets of infinite intensity. -/
public theorem familyPoisson_bind (h : PoissonCountsOn Q W ν (Ioi 0)) :
    Q.bind W = ν.restrict (Ioi 0) := by
  let μ := intPos ν
  have hσ : SigmaFinite μ := h.1
  apply Measure.ext_of_iUnion_eq_univ (iUnion_spanningSets μ)
  intro n
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.bind_apply (hs.inter (measurableSet_spanningSets ..)) h.2.1]
  exact count_mean h (hs.inter (measurableSet_spanningSets ..))
    ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n))

private noncomputable def damp (v : ℝ≥0∞) := ENNReal.ofReal (1 - exp (-v.toReal))

private theorem damp_le (v : ℝ≥0∞) : damp v ≤ v := by
  calc damp v ≤ ENNReal.ofReal v.toReal :=
         ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (-v.toReal)])
       _ ≤ v := ENNReal.ofReal_toReal_le

private theorem damp_real (v : ℝ≥0∞) : (damp v).toReal = 1 - exp (-v.toReal) :=
  ENNReal.toReal_ofReal (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)))

private theorem level_sum (v : SimpleFunc ℝ ℝ≥0∞) (g : ℝ≥0∞ → ℝ≥0∞) (hg : g 0 = 0) (μ : Measure ℝ) :
    (∫⁻ y, g (v y) ∂μ) = ∑ i : (v.range.erase 0), g i * μ (v ⁻¹' {i.val}) := by
  classical
  change (∫⁻ y, v.map g y ∂μ) = _
  rw [SimpleFunc.lintegral_eq_lintegral, SimpleFunc.map_lintegral,
    Finset.sum_coe_sort _ (fun i => g i * μ (v ⁻¹' {i}))]
  symm
  exact Finset.sum_subset (Finset.erase_subset ..) fun i hi hn => by
    have hz : i = 0 := by_contra fun h => hn (Finset.mem_erase.mpr ⟨h, hi⟩)
    simp [hz, hg]

private theorem simple_laplace (h : PoissonCountsOn Q W ν (Ioi 0))
    (v : SimpleFunc ℝ ℝ≥0∞) (hv : ∀ y, v y < ⊤) (hfin : intPos ν (Function.support v) < ⊤) :
    (∫ x, exp (-(∫⁻ y, v y ∂W x).toReal) ∂Q) =
      exp (-(∫⁻ y, damp (v y) ∂intPos ν).toReal) := by
  classical
  let ι := ↥(v.range.erase 0)
  let C (i : ι) := v ⁻¹' {i.val}
  have hi (i : ι) : i.val ≠ ⊤ := by
    obtain ⟨y, hy⟩ := SimpleFunc.mem_range.mp (Finset.mem_erase.mp i.prop).2
    exact hy ▸ (hv y).ne
  have hm (i : ι) : MeasurableSet (C i) := v.measurableSet_preimage _
  have hf (i : ι) : intPos ν (C i) < ⊤ := by
    apply (measure_mono ?_).trans_lt hfin
    intro y hy
    change v y ≠ 0
    rw [show v y = i.val from hy]
    exact (Finset.mem_erase.mp i.prop).1
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := fun i j hij =>
    Disjoint.preimage v (disjoint_singleton.mpr (Subtype.coe_injective.ne hij))
  have hae (i : ι) : ∀ᵐ x ∂Q, W x (C i) < ⊤ := ae_lt_top'
    ((Measure.measurable_coe (hm i)).comp_aemeasurable h.2.1)
    (by rw [count_mean h (hm i) (hf i)]; exact (hf i).ne)
  have hlhs : (fun x => exp (-(∫⁻ y, v y ∂W x).toReal)) =ᵐ[Q]
      (fun x => ∏ i : ι, exp (-(i.val.toReal * (W x (C i)).toReal))) := by
    filter_upwards [ae_all_iff.mpr hae] with x hx
    have he := level_sum v id rfl (W x)
    simp only [id_eq] at he
    rw [he, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (hi i) (hx i).ne),
      ← Real.exp_sum, Finset.sum_neg_distrib]
    simp only [ENNReal.toReal_mul, C]
  let K (i : ι) (w : ℝ≥0∞) := exp (-(i.val.toReal * w.toReal))
  have hK (i : ι) : Measurable (K i) := by dsimp [K]; fun_prop
  have hind := count_indep h C hm hf hd
  have law (i : ι) := count_law h (hm i) (hf i)
  have each (i : ι) : (∫ x, K i (W x (C i)) ∂Q) =
      exp (-((intPos ν (C i)).toReal * (1 - exp (-i.val.toReal)))) := by
    refine ((law i).integral_comp (f := K i) (hK i).aestronglyMeasurable).trans ?_
    rw [integral_map measurable_from_nat.aemeasurable (hK i).aestronglyMeasurable]
    have hpow (j : ℕ) : exp (-(i.val.toReal * j)) = exp (-i.val.toReal) ^ j := by
      rw [← exp_nat_mul, mul_neg, mul_comm]
    simp only [K, ENNReal.toReal_natCast, hpow]
    change MathlibExt.Probability.pgf id _ (exp (-i.val.toReal)) = _
    rw [MathlibExt.Biology.PopulationGenetics.Haldane.pgf_poissonMeasure,
      ENNReal.coe_toNNReal_eq_toReal]
    congr 1
    ring
  rw [integral_congr_ae hlhs, hind.integral_fun_prod_comp (f := K) (fun i => (law i).aemeasurable)
    (fun i => (hK i).aestronglyMeasurable)]
  simp_rw [each]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, level_sum v damp (by simp [damp]),
    ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top
      (show damp i.val ≠ ⊤ from ENNReal.ofReal_ne_top) (hf i).ne)]
  simp only [ENNReal.toReal_mul, damp_real, C, mul_comm]

private theorem finite_lintegral_ae (h : PoissonCountsOn Q W ν (Ioi 0)) {f : ℝ → ℝ≥0∞}
    (hm : Measurable f) (hf : (∫⁻ y, f y ∂intPos ν) ≠ ⊤) : ∀ᵐ x ∂Q, (∫⁻ y, f y ∂W x) ≠ ⊤ := by
  refine (ae_lt_top' ((Measure.measurable_lintegral hm).comp_aemeasurable h.2.1) ?_).mono
    (fun _ hx => hx.ne)
  change (∫⁻ x, ∫⁻ y, f y ∂W x ∂Q) ≠ ⊤
  rwa [← Measure.lintegral_bind h.2.1 hm.aemeasurable, familyPoisson_bind h]

private theorem en_laplace [IsProbabilityMeasure Q] (h : PoissonCountsOn Q W ν (Ioi 0))
    {f : ℝ → ℝ≥0∞} (hm : Measurable f) (hff : ∀ y, f y ≠ ⊤)
    (hf : (∫⁻ y, f y ∂intPos ν) ≠ ⊤) :
    (∫ x, exp (-(∫⁻ y, f y ∂W x).toReal) ∂Q) = exp (-(∫⁻ y, damp (f y) ∂intPos ν).toReal) := by
  let v := SimpleFunc.eapprox f
  have hv (n) := (v n).measurable
  have hvf (n y) : v n y ≠ ⊤ := (SimpleFunc.eapprox_lt_top f n y).ne
  have hvlim (y : ℝ) : Tendsto (fun n => v n y) atTop (𝓝 (f y)) := SimpleFunc.tendsto_eapprox hm y
  have hmono (y : ℝ) : Monotone (fun n => v n y) := fun _ _ hi => SimpleFunc.monotone_eapprox f hi y
  have hF (μ : Measure ℝ) : Tendsto (fun n => ∫⁻ y, v n y ∂μ) atTop (𝓝 (∫⁻ y, f y ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => (hv n).aemeasurable) (ae_of_all _ hmono)
      (ae_of_all _ hvlim)
  have left := tendsto_integral_of_dominated_convergence (μ := Q)
    (F := fun n x => exp (-(∫⁻ y, v n y ∂W x).toReal))
    (f := fun x => exp (-(∫⁻ y, f y ∂W x).toReal))
    (fun _ => (1 : ℝ)) (fun n => ((Measure.measurable_lintegral (hv n)).comp_aemeasurable
      h.2.1).ennreal_toReal.neg.exp.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
    ((finite_lintegral_ae h hm hf).mono fun x hx =>
      (((ENNReal.continuousAt_toReal hx).tendsto.comp (hF (W x))).neg.rexp))
  have hd : Measurable damp := by unfold damp; fun_prop
  have hdl : Tendsto (fun n => ∫⁻ y, damp (v n y) ∂intPos ν) atTop
      (𝓝 (∫⁻ y, damp (f y) ∂intPos ν)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone (fun n => (hd.comp (hv n)).aemeasurable)
    · refine ae_of_all _ fun y n m hnm => ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ 1)
      exact exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono (hvf m y) (hmono y hnm)))
    · refine ae_of_all _ fun y => ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      exact (((ENNReal.continuousAt_toReal (hff y)).tendsto.comp (hvlim y)).neg.rexp).const_sub 1
  have hdFin := ne_top_of_le_ne_top hf (lintegral_mono (fun y => damp_le (f y)))
  apply tendsto_nhds_unique left
  apply (((ENNReal.continuousAt_toReal hdFin).tendsto.comp hdl).neg.rexp).congr
  intro n
  exact (simple_laplace h (v n) (SimpleFunc.eapprox_lt_top f n)
    (measure_support_eapprox_lt_top hm hf n)).symm

/-- The exponential formula for any integrable nonnegative test function, under the frozen
finite-count specification. The family intensity need not be a finite measure. -/
public theorem familyPoisson_laplace [IsProbabilityMeasure Q] (h : PoissonCountsOn Q W ν (Ioi 0))
    {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ y, 0 ≤ f y) (hf : Integrable f (ν.restrict (Ioi 0))) :
    (∫ x, exp (-(∫ y, f y ∂W x)) ∂Q) = exp (-(∫ y, (1 - exp (-f y)) ∂ν.restrict (Ioi 0))) := by
  let F (y : ℝ) := ENNReal.ofReal (f y)
  have hF : Measurable F := hm.ennreal_ofReal
  have hfin : (∫⁻ y, F y ∂intPos ν) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hn)]; exact ENNReal.ofReal_ne_top
  have hrep (μ : Measure ℝ) : (∫ y, f y ∂μ) = (∫⁻ y, F y ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable
  have hrep' : (∫ y, (1 - exp (-f y)) ∂intPos ν) = (∫⁻ y, damp (F y) ∂intPos ν).toReal := by
    simp only [damp, F, ENNReal.toReal_ofReal (hn _)]
    apply integral_eq_lintegral_of_nonneg_ae _ (by fun_prop)
    exact ae_of_all _ fun y => sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hn y)))
  change _ = exp (-(∫ y, (1 - exp (-f y)) ∂intPos ν))
  simp_rw [hrep, hrep']
  exact en_laplace h hF (fun _ => ENNReal.ofReal_ne_top) hfin

private theorem test_data (h : PoissonCountsOn Q W ν (Ioi 0)) {f : ℝ → ℝ} (hm : Measurable f)
    (hn : ∀ r, 0 ≤ f r) (hf : Integrable f (intPos ν)) :
    (∀ᵐ x ∂Q, Integrable f (W x)) ∧ Integrable (fun x => ∫ y, f y ∂W x) Q := by
  let F (r : ℝ) := ENNReal.ofReal (f r)
  let M (x : Θ) := ∫⁻ y, F y ∂W x
  have hM : AEMeasurable M Q :=
    (Measure.measurable_lintegral hm.ennreal_ofReal).comp_aemeasurable h.2.1
  have hi : (∫⁻ y, F y ∂intPos ν) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hn)]; exact ENNReal.ofReal_ne_top
  have hbd : (∫⁻ x, M x ∂Q) ≠ ⊤ := by
    change (∫⁻ x, ∫⁻ y, F y ∂W x ∂Q) ≠ ⊤
    rwa [← Measure.lintegral_bind h.2.1 hm.ennreal_ofReal.aemeasurable, familyPoisson_bind h]
  constructor
  · filter_upwards [finite_lintegral_ae h hm.ennreal_ofReal hi] with x hx
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_of_nonneg (hn _)] using hx.lt_top
  · have he (x : Θ) : (∫ y, f y ∂W x) = (M x).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable
    simp_rw [he]
    exact integrable_toReal_of_lintegral_ne_top hM hbd

/-- An integrable nonnegative test function is integrable against almost every realized
family measure, and its integral is itself integrable on the sampling space. -/
public theorem familyPoisson_test_integrable (h : PoissonCountsOn Q W ν (Ioi 0)) {f : ℝ → ℝ}
    (hm : Measurable f) (hn : ∀ r, 0 ≤ f r) (hf : Integrable f (ν.restrict (Ioi 0))) :
    (∀ᵐ x ∂Q, Integrable f (W x)) ∧ Integrable (fun x => ∫ y, f y ∂W x) Q := test_data h hm hn hf

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
