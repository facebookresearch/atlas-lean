/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Square-integrable slices as a Hilbert-valued function

The distances to a dense sequence determine the slice. Their squares are integrals of
scalar squared differences and hence measurable up to null sets by Fubini.
-/

namespace MeasureTheory.L2Slices

open Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {u : X → Y → ℝ} {f g : Y → ℝ}

/-- The class of a real function in `L²(ν)`, set to zero if it is not in `L²(ν)`. -/
@[expose] public def pack (ν : Measure Y) (f : Y → ℝ) : Lp ℝ 2 ν := by
  classical
  exact if h : MemLp f 2 ν then h.toLp f else 0

/-- For a square-integrable function `pack` is its `MemLp.toLp` class. -/
public lemma pack_eq (hf : MemLp f 2 ν) : pack ν f = hf.toLp f := by
  exact dite_eq_left hf

/-- By `CDIS.inner_toLp_two`, the inner product of two packed square-integrable functions
is the integral of their pointwise product. -/
public lemma inner_pack (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ⟪pack ν f, pack ν g⟫ = ∫ y, f y * g y ∂ν := by
  rw [pack_eq hf, pack_eq hg, CDIS.inner_toLp_two hf hg]

private lemma sq_dist (hf : MemLp f 2 ν) (v : Lp ℝ 2 ν) :
    dist (pack ν f) v ^ 2 = ∫ y, (f y - v y) ^ 2 ∂ν := by
  have h := CDIS.norm_toLp_two (hf.sub (Lp.memLp v))
  rw [MemLp.toLp_sub hf (Lp.memLp v), Lp.toLp_coeFn] at h
  rw [dist_eq_norm, pack_eq hf, h, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rfl

variable [IsFiniteMeasure μ] [SFinite ν]

/-- For a finite first measure and an s-finite second measure, a real square-integrable
function on the product has square-integrable slices almost everywhere. -/
public theorem ae_mem (hu : MemLp (Function.uncurry u) 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (u x) 2 ν := by
  filter_upwards [hu.aestronglyMeasurable.prodMk_left, hu.integrable_sq.prod_right_ae]
    with x hm hi using (memLp_two_iff_integrable_sq hm).mpr hi

private lemma dist_measurable (hu : MemLp (Function.uncurry u) 2 (μ.prod ν)) (v : Lp ℝ 2 ν) :
    AEMeasurable (fun x => dist (pack ν (u x)) v) μ := by
  have h := (hu.sub ((Lp.memLp v).comp_snd μ)).integrable_sq.integral_prod_left
  refine h.aestronglyMeasurable.aemeasurable.sqrt.congr ?_
  filter_upwards [ae_mem hu] with x hx
  change Real.sqrt (∫ y, (u x y - v y) ^ 2 ∂ν) = dist (pack ν (u x)) v
  rw [← sq_dist hx, Real.sqrt_sq dist_nonneg]

private lemma path_measurable [IsSeparable ν]
    (hu : MemLp (Function.uncurry u) 2 (μ.prod ν)) :
    AEStronglyMeasurable (fun x => pack ν (u x)) μ := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasurableSpace (Lp ℝ 2 ν) := borel _
  let : BorelSpace (Lp ℝ 2 ν) := ⟨rfl⟩
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq (Lp ℝ 2 ν)
  let e (w : Lp ℝ 2 ν) (i : ℕ) := dist w (v i)
  have he : Measurable e := Measurable.of_eval fun i =>
    (continuous_id.dist (continuous_const (y := v i))).measurable
  have hi : Function.Injective e := by
    intro f g h
    have hfg : (fun w => dist f w) = (fun w => dist g w) :=
      hv.equalizer (continuous_const.dist continuous_id) (continuous_const.dist continuous_id) h
    exact dist_eq_zero.mp (by simpa using congrFun hfg g)
  apply AEMeasurable.aestronglyMeasurable
  rw [← (he.measurableEmbedding hi).aemeasurable_comp_iff]
  exact AEMeasurable.of_eval fun i => dist_measurable hu (v i)

/-- For finite `μ` and s-finite separable `ν`, a real square-integrable function on the
product gives a square-integrable `L²(ν)`-valued map of the first variable. -/
public theorem mem_pack [IsSeparable ν] (hu : MemLp (Function.uncurry u) 2 (μ.prod ν)) :
    MemLp (fun x => pack ν (u x)) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (path_measurable hu)]
  refine hu.integrable_sq.integral_prod_left.congr ?_
  filter_upwards [ae_mem hu] with x hx
  rw [pack_eq hx, CDIS.norm_toLp_two hx, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rfl

/-- For finite `μ` and s-finite separable `ν`, the real `L²(ν)` norm of the slices of a
real square-integrable function on the product is square-integrable for `μ`. -/
public theorem mem_norm [IsSeparable ν] (hu : MemLp (Function.uncurry u) 2 (μ.prod ν)) :
    MemLp (fun x => (eLpNorm (u x) 2 ν).toReal) 2 μ := by
  refine (mem_pack hu).norm.ae_eq ?_
  filter_upwards [ae_mem hu] with x hx
  rw [pack_eq hx, Lp.norm_toLp]

end

end MeasureTheory.L2Slices
