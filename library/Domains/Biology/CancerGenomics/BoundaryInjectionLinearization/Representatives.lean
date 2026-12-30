/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjection
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Representatives of paths on the injection cylinders

Use geometric approximation by a fixed dense sequence to select a jointly measurable
representative of a spatial class. This works slice by slice, including the two endpoints.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal InnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (IsContL2)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

variable {n : ℕ} {μ : Measure (E n)} {ν : Measure ℝ}

private theorem fast_limit (f : Lp ℝ 2 μ) (u : ℕ → Lp ℝ 2 μ)
    (h : ∀ k, dist f (u k) < (1 / 2 : ℝ) ^ k) :
    (fun x => limUnder atTop fun k => u k x) =ᵐ[μ] f := by
  have hsum : Summable (fun k => ‖u k - f‖) := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
    rw [← dist_eq_norm, dist_comm]
    exact (h k).le
  have hfin : ∑' k, eLpNorm (⇑(u k) - ⇑f) 2 μ ≠ ∞ := by
    have he := tsum_eNorm_ne_top_iff_summable_norm.mpr hsum
    simpa only [← Lp.edist_def, eDist_eq_eNorm_sub] using he
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) hfin] with x hx
  exact (tendsto_iff_norm_sub_tendsto_zero.mpr hx.tendsto_atTop_zero).limUnder_eq

private theorem select_slice [IsFiniteMeasure μ] [MeasurableSpace (Lp ℝ 2 μ)]
    [BorelSpace (Lp ℝ 2 μ)] :
    ∃ g : Lp ℝ 2 μ → E n → ℝ, Measurable (Function.uncurry g) ∧ ∀ f, g f =ᵐ[μ] f := by
  classical
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let d := TopologicalSpace.denseSeq ↥(Lp ℝ 2 μ)
  have h (k : ℕ) (f : Lp ℝ 2 μ) : ∃ j, dist f (d j) < (1 / 2 : ℝ) ^ k :=
    (TopologicalSpace.denseRange_denseSeq _).exists_dist_lt f (by positivity)
  let i (k : ℕ) (f : Lp ℝ 2 μ) := Nat.find (h k f)
  have hi (k : ℕ) : Measurable (i k) := measurable_find (h k) fun j =>
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet
  let a (k : ℕ) (z : Lp ℝ 2 μ × E n) := d (i k z.1) z.2
  have ha (k : ℕ) : StronglyMeasurable (a k) := by
    have hd : Measurable (fun p : E n × ℕ => d p.2 p.1) :=
      measurable_from_prod_countable_left fun j => (Lp.stronglyMeasurable (d j)).measurable
    exact (hd.comp (measurable_snd.prodMk ((hi k).comp measurable_fst))).stronglyMeasurable
  exact ⟨fun f x => limUnder atTop fun k => a k (f, x),
    (StronglyMeasurable.limUnder (l := atTop) ha).measurable,
    fun f => fast_limit f (fun k => d (i k f)) (fun k => Nat.find_spec (h k f))⟩

/-- Every square-integrable path of spatial `L²(μ)` classes for a finite measure `μ` admits
an `L²(ν × μ)` representative equal to the prescribed spatial class at **every** time. -/
public theorem realize [IsFiniteMeasure μ] {f : ℝ → Lp ℝ 2 μ} (hf : MemLp f 2 ν) :
    ∃ g : ℝ → E n → ℝ, MemLp (Function.uncurry g) 2 (ν.prod μ) ∧ ∀ t, g t =ᵐ[μ] f t := by
  borelize ↥(Lp ℝ 2 μ)
  obtain ⟨g, hg, he⟩ := select_slice (μ := μ)
  refine ⟨fun t => g (f t), ?_, fun t => he _⟩
  have hm : AEStronglyMeasurable (Function.uncurry fun t => g (f t)) (ν.prod μ) :=
    (hg.comp_aemeasurable (hf.aestronglyMeasurable.aemeasurable.comp_fst.prodMk
      measurable_snd.aemeasurable)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  refine (integrable_prod_iff (hm.norm.pow 2)).2 ⟨.of_forall fun t => ?_, ?_⟩
  · have ht := (Lp.memLp (f t)).ae_eq (he (f t)).symm
    exact (memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).1 ht
  · apply ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).congr
    refine .of_forall fun t => ?_
    change ‖f t‖ ^ 2 = ∫ x, ‖‖g (f t) x‖ ^ 2‖ ∂μ
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he (f t)] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]

/-- Representatives agreeing with a continuous spatial path on every slice of `[0,T]`
satisfy the scalar continuity predicate for the injection problem. -/
public theorem cont_volume {Ω : Set (E n)} {T : ℝ} {f : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    {g : ℝ → E n → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, g t =ᵐ[volume.restrict Ω] f t) : IsContL2 T Ω g := by
  refine ⟨fun t ht => (Lp.memLp _).ae_eq (he t ht).symm, fun s hs => ?_⟩
  have hl := (hf s hs).edist (tendsto_const_nhds (x := f s))
  rw [edist_self] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (Lp.edist_def _ _).trans (eLpNorm_congr_ae ((he t ht).sub (he s hs)).symm)

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
