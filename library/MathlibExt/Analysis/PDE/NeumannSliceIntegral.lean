/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannSlices
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Integrability of the spatial slices

Measure the distance of each slice to a fixed spatial field by a scalar integral.
Separability of the spatial L² space then gives strong measurability after
discarding a single null set of times.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {n : ℕ} {U : Set (E n)} {T : ℝ}

local notation "I" => Ioo (0 : ℝ) T

private theorem by_distance {H : Type*} [MetricSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {f : ℝ → H}
    (h : ∀ v, Measurable (fun t => dist (f t) v)) : Measurable f := by
  refine measurable_of_isOpen fun s hs => ?_
  choose r hr hsub using fun v : s => Metric.isOpen_iff.mp hs v v.property
  have he : s = ⋃ v : s, Metric.ball v.val (r v) := by
    refine subset_antisymm (fun v hv => ?_) (iUnion_subset hsub)
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr _)⟩
  obtain ⟨d, hd, he'⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun v : s => Metric.ball v.val (r v)) (fun _ => Metric.isOpen_ball)
  rw [he, ← he']
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hd fun v _ => measurableSet_lt (h v.val) measurable_const

private theorem slice_strong (u : SpaceTimeL2 U T) :
    AEStronglyMeasurable (slice u) (volume.restrict I) := by
  classical
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let := borel (ScalarL2 U)
  let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  obtain ⟨s, hs, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (slice_ae u))
  let f := s.piecewise (fun _ => (0 : ScalarL2 U)) (slice u)
  have hf : Measurable f := by
    apply by_distance
    intro v
    let g := fun z : E n × ℝ => (u z - v z.1) ^ 2
    have hg : StronglyMeasurable g := by
      exact (((Lp.stronglyMeasurable u).measurable.sub
        ((Lp.stronglyMeasurable v).measurable.comp measurable_fst)).pow_const 2).stronglyMeasurable
    have he : (fun t => dist (f t) v) = s.piecewise (fun _ => dist (0 : ScalarL2 U) v)
        (fun t => Real.sqrt (∫ x in U, g (x, t))) := by
      funext t
      by_cases ht : t ∈ s
      · simp [f, ht]
      have hu : ⇑(slice u t) =ᵐ[volume.restrict U] fun x => u (x, t) :=
        of_not_not fun h => ht (hs h)
      have hd : ⇑(slice u t - v) =ᵐ[volume.restrict U] fun x => u (x, t) - v x :=
        (Lp.coeFn_sub _ _).trans (hu.sub EventuallyEq.rfl)
      simp only [f, piecewise_eq_of_notMem _ _ _ ht, dist_eq_norm, g, sq]
      rw [← pairing hd hd, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [he]
    exact measurable_const.piecewise hm (hg.integral_prod_left'.measurable.sqrt)
  refine hf.stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_iff.mpr (show volume.restrict I {t | ¬t ∉ s} = 0 by simpa using hz)]
    with t ht
  simp [f, ht]

/-- Spatial slices of a cylinder L² field are in L² of time with values in
spatial L². -/
public theorem slice_memLp (u : SpaceTimeL2 U T) :
    MemLp (slice u) 2 (volume.restrict I) := by
  rw [memLp_two_iff_integrable_sq_norm (slice_strong u)]
  simpa only [real_inner_self_eq_norm_sq] using (inner_slices u u).1

/-- Spatial slices are Bochner integrable over the finite time interval by
`MemLp.integrable`. -/
public theorem slice_integrable (u : SpaceTimeL2 U T) :
    Integrable (slice u) (volume.restrict I) :=
  (slice_memLp u).integrable (by norm_num)

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
