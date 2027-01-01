/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.WarsawCircle.Paths
public import MathlibExt.Topology.Homotopy.WarsawCircle.Planar
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The vertical collapse has no continuous real lift

Along one traversal the real angle tends to zero from above, but the same point of the
vertical interval is also reached at real angle one. A continuous lift on the whole
space would give incompatible limits there.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.3, Exercise 7, printed p. 79.
-/

public noncomputable section

open Set Filter Real Function Topology ContinuousMap
open scoped unitInterval
namespace WarsawCircle

private def start : Parameter := ⟨1, by norm_num⟩
private abbrev base := param start
private lemma angle_start : angle start = 1 := min_self _
private lemma level_start : level start = -1 := by
  rw [level_large start (by rfl)]; norm_num [start]
private lemma projection_base : projection base = 0 := by
  change ((angle start : ℝ) : UnitAddCircle) = 0; rw [angle_start, AddCircle.coe_period]

private def bottom (n : ℕ) : Parameter :=
  ⟨min (TopologistsSineCurve.xSeq (-1) n) cutoff,
    lt_min (TopologistsSineCurve.xSeq_pos _ _) cutoff_pos,
    (min_le_right ..).trans (by linarith [cutoff_lt_one])⟩
private lemma bottom_le (n : ℕ) : (bottom n).val ≤ cutoff := min_le_right ..
private lemma angle_bottom (n : ℕ) : angle (bottom n) = (bottom n).val :=
  min_eq_left ((bottom_le n).trans cutoff_lt_one.le)
private lemma level_bottom (n : ℕ) : level (bottom n) = -1 := by
  rw [level_small _ ((bottom_le n).trans cutoff_lt_one.le)]
  rcases le_total (TopologistsSineCurve.xSeq (-1) n) cutoff with h | h
  · rw [height_eq (bottom_le n)]; change sin (min _ _)⁻¹ = -1
    rw [min_eq_left h]; exact TopologistsSineCurve.sin_inv_xSeq (by norm_num) n
  · exact height_tail (by change cutoff ≤ min _ _; rw [min_eq_right h])

private lemma bottom_lim : Tendsto (fun n => angle (bottom n)) atTop (𝓝 0) := by
  simp only [angle_bottom]; change Tendsto (fun n => min _ cutoff) _ _
  simpa only [min_eq_left cutoff_pos.le] using
    ((TopologistsSineCurve.xSeq_tendsto (-1)).min (tendsto_const_nhds (x := cutoff)))
private lemma seam_lim : Tendsto (fun n => param (bottom n)) atTop (𝓝 base) := by
  apply tendsto_subtype_rng.mpr; change Tendsto (fun n => raw (bottom n)) _ (𝓝 (raw start))
  apply Filter.Tendsto.prodMk_nhds
  · change Tendsto (fun n => ((angle (bottom n) : ℝ) : UnitAddCircle)) _
      (𝓝 ((angle start : ℝ) : UnitAddCircle))
    rw [angle_start, AddCircle.coe_period]
    exact (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp bottom_lim
  · change Tendsto (fun n => level (bottom n)) _ (𝓝 (level start))
    simp only [level_bottom, level_start]; exact tendsto_const_nhds

/-- **A multiple of the Warsaw circle collapse lifts to the real line only in degree zero.**
Let $q$ collapse the limiting interval of the Warsaw circle to angle zero. For an integer
$k$, the circle-valued map $kq$ has a continuous real lift through $\mathbb R\to\mathbb R/\mathbb Z$
exactly when $k=0$. In particular the quotient map itself has no real lift.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 7, printed p. 79, for the quotient map. The obstruction for all nonzero
integer multiples is derived here. -/
theorem lift_iff (k : ℤ) :
    (∃ L : C(Space, ℝ), ∀ w, (L w : UnitAddCircle) = k • projection w) ↔ k = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨L, hL⟩
    let : ContractibleSpace Parameter := (convex_Ioc (𝕜 := ℝ) (0 : ℝ) 3).contractibleSpace
      ⟨1, by norm_num⟩
    let M : C(Parameter, ℝ) := ⟨fun t => k • (angle t - 1) + L base,
      ((continuous_angle.sub continuous_const).const_smul k).add continuous_const⟩
    have eq0 : (L base : UnitAddCircle) = 0 := by rw [hL, projection_base, smul_zero]
    have eq (t : Parameter) : (L (param t) : UnitAddCircle) = (M t : UnitAddCircle) := by
      change _ = ((k • (angle t - 1) + L base : ℝ) : UnitAddCircle)
      rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_sub, AddCircle.coe_period,
        eq0, sub_zero, add_zero]; exact hL _
    have same : (L ∘ param) = M := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (L.continuous.comp param.continuous) M.continuous (funext eq) start (by simp [M, angle_start])
    have h₁ : Tendsto (fun n => L (param (bottom n))) atTop (𝓝 (L base)) :=
      L.continuous.continuousAt.tendsto.comp seam_lim
    have h₂ : Tendsto (fun n => M (bottom n)) atTop (𝓝 (k • (0 - 1 : ℝ) + L base)) :=
      ((bottom_lim.sub_const 1).const_smul k).add_const _
    have e : L base = k • (0 - 1 : ℝ) + L base := tendsto_nhds_unique h₁
      (h₂.congr (fun n => (congrFun same (bottom n)).symm))
    simpa using e
  · rintro rfl; exact ⟨ContinuousMap.const _ 0, fun w => by simp⟩

/-- **The Warsaw circle is simply connected but its collapse map has no real lift.**
The Warsaw circle is simply connected, but the map collapsing its limiting vertical
interval to a point has no continuous lift through the real covering of the circle.
In particular the Warsaw circle is not locally path-connected.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 7, printed p. 79. -/
theorem lifting_counterexample : SimplyConnectedSpace Space ∧
    (¬ ∃ L : C(Space, ℝ), ∀ w, (L w : UnitAddCircle) = projection w) ∧
    ¬ LocallyPathConnectedSpace Space := by
  have no : ¬ ∃ L : C(Space, ℝ), ∀ w, (L w : UnitAddCircle) = projection w := by
    intro h; exact one_ne_zero ((lift_iff 1).1 (by simpa using h))
  refine ⟨simplyConnected, no, fun h => ?_⟩
  let : SimplyConnectedSpace Space := simplyConnected
  let : LocallyPathConnectedSpace Space := h
  obtain ⟨L, hL, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    projection base 0 projection_base.symm
  exact no ⟨L, fun w => congrFun hL.2 w⟩

private abbrev planeChart : Space ≃ₜ range planar :=
  isClosedEmbedding_planar.isEmbedding.toHomeomorph

/-- **The planar quasi-circle has a quotient onto the circle with no continuous real lift.**
Give the planar image of the Warsaw circle its subspace topology. It is simply connected.
The angular projection transported to this image is a quotient map to $\mathbb R/\mathbb Z$;
no continuous function on the image represents this projection by real values.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 7, printed p. 79. -/
theorem planar_counterexample : SimplyConnectedSpace (range planar) ∧
    ∃ q : C(range planar, UnitAddCircle),
      (∀ w : Space, q ⟨planar w, mem_range_self w⟩ = projection w) ∧
      IsQuotientMap q ∧ ¬ ∃ L : C(range planar, ℝ), ∀ z, (L z : UnitAddCircle) = q z := by
  let q := projection.comp ⟨planeChart.symm, planeChart.symm.continuous⟩
  have he (w : Space) : q (planeChart w) = projection w :=
    congrArg projection (planeChart.symm_apply_apply w)
  refine ⟨planeChart.toHomotopyEquiv.simplyConnectedSpace_iff.mp simplyConnected, q, he,
    compact_quotient.2.comp planeChart.symm.isQuotientMap, ?_⟩
  rintro ⟨L, hL⟩; exact lifting_counterexample.2.1
    ⟨L.comp ⟨planeChart, planeChart.continuous⟩, fun w => (hL _).trans (he w)⟩

end WarsawCircle
