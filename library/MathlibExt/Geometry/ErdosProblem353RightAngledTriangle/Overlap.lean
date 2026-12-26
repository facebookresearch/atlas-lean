/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Small displacements with a Lipschitz inverse

The compact-set argument in `MathlibExt.Geometry.ErdosProblem353IsoscelesTriangleHolds`
uses a measure-preserving map. Here the inverse has a Lipschitz bound on the image of
the compact set. In dimension `d` this gives a lower bound of `2⁻ᵈ` times the original
Hausdorff measure. Choose the open neighborhood with less excess measure than this bound.
The overlap argument only requires measurability of the compact set.
-/

open Function MeasureTheory Metric Module Set
open scoped ENNReal

namespace MathlibExt.Geometry.ErdosProblem353Wanted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma image_measure_lower {K : Set E} {T : E → E}
    (h : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 2 * dist (T x) (T y)) :
    μH[finrank ℝ E] K / 2 ^ finrank ℝ E ≤ μH[finrank ℝ E] (T '' K) := by
  have hinj : InjOn T K := by
    intro x hx y hy he
    have hxy := h x hx y hy
    rw [he, dist_self, mul_zero] at hxy
    exact dist_le_zero.mp hxy
  have hi : LipschitzOnWith 2 (invFunOn T K) (T '' K) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy]
    simpa using h x hx y hy
  have ht := hi.hausdorffMeasure_image_le (d := finrank ℝ E) (Nat.cast_nonneg _)
  rw [hinj.invFunOn_image Subset.rfl, ENNReal.rpow_natCast] at ht
  apply (ENNReal.div_le_iff' (pow_ne_zero _ (by norm_num))
    (ENNReal.pow_ne_top (by norm_num))).2
  simpa using ht

variable [FiniteDimensional ℝ E]

/-- Let `A` be an unbounded measurable set of positive additive Haar measure in
a finite-dimensional real normed space. Suppose that outside the open ball of radius
two about each center `c`, the map `G c` moves each `x` at most `2 / dist x c`
and its inverse on the image is 2-Lipschitz. Then some `c` and `x` in `A` have
distance at least two and satisfy `G c x ∈ A`. Derived here using Hausdorff measure. -/
public theorem exists_distant_pair {ν : Measure E} [ν.IsAddHaarMeasure]
    {A : Set E} (hA : MeasurableSet A) (hpos : 0 < ν A) (hu : ¬ Bornology.IsBounded A)
    (G : E → E → E) (hclose : ∀ c x, 2 ≤ dist x c → dist (G c x) x ≤ 2 / dist x c)
    (hinv : ∀ c x y, 2 ≤ dist x c → 2 ≤ dist y c → dist x y ≤ 2 * dist (G c x) (G c y)) :
    ∃ c ∈ A, ∃ x ∈ A, 2 ≤ dist x c ∧ G c x ∈ A := by
  let μ : Measure E := μH[finrank ℝ E]
  have hμ : 0 < μ A := by
    have hac : ν ≪ μ := Measure.absolutelyContinuous_isAddHaarMeasure ν μ
    exact pos_iff_ne_zero.mpr fun h => hpos.ne' (hac h)
  obtain ⟨K, hKA, hK, hKpos⟩ := hA.exists_lt_isCompact hμ
  have hε : 0 < μ K / 2 ^ finrank ℝ E :=
    ENNReal.div_pos hKpos.ne' (ENNReal.pow_ne_top (by norm_num))
  obtain ⟨U, hKU, hU, hsize⟩ := K.exists_isOpen_lt_add (μ := μ) hK.measure_lt_top.ne hε.ne'
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  obtain ⟨c, hc, hbig⟩ : ∃ c ∈ A, M + 2 + 2 / δ < ‖c‖ := by
    by_contra! h
    exact hu (isBounded_iff_forall_norm_le.mpr ⟨_, h⟩)
  have hfar (x : E) (hx : x ∈ K) : 2 ≤ dist x c ∧ 2 / dist x c < δ := by
    have ht := dist_triangle c x 0
    rw [dist_zero_right, dist_comm c x, dist_zero_right] at ht
    have hd : 2 + 2 / δ < dist x c := by linarith only [hM x hx, ht, hbig]
    have hr : 2 ≤ dist x c := by linarith only [hd, show 0 < 2 / δ by positivity]
    refine ⟨hr, (div_lt_iff₀ (by linarith only [hr])).2 ?_⟩
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp (by linarith only [hd])
  have him : G c '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hr, hd⟩ := hfar x hx
    exact hδU (mem_thickening_iff.mpr ⟨x, hx, (hclose c x hr).trans_lt hd⟩)
  have hlow : μ K / 2 ^ finrank ℝ E ≤ μ (G c '' K) :=
    image_measure_lower fun x hx y hy => hinv c x y (hfar x hx).1 (hfar y hy).1
  obtain ⟨_, hy, x, hx, rfl⟩ := nonempty_inter_of_measure_lt_add' μ
    hK.isClosed.measurableSet hKU him (hsize.trans_le (add_le_add le_rfl hlow))
  exact ⟨c, hc, x, hKA hx, (hfar x hx).1, hKA hy⟩

end MathlibExt.Geometry.ErdosProblem353Wanted
