/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.PathDistance

/-!
# Truncated distances from a vertex or an edge interior

On each edge a truncated vertex distance is the minimum of the cutoff and the two
routes through its endpoints. A truncated interior distance is constant off its edge.
These formulas have Lipschitz constant one before passing to the path metric.
-/

@[expose] public noncomputable section
namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization

variable {G : WeightedMultigraph}

/-- **Positive length bound.** The edge lengths have a positive common lower bound,
including vacuously when the graph has no edges. -/
theorem exists_clearance (G : WeightedMultigraph) : ∃ c : ℝ, 0 < c ∧ ∀ e, c ≤ G.length e := by
  classical
  let S := insert (1 : ℝ) (Finset.univ.image G.length)
  have hS : S.Nonempty := Finset.insert_nonempty ..
  refine ⟨S.min' hS, ?_, fun e => Finset.min'_le _ _ (Finset.mem_insert_of_mem ?_)⟩
  · have hm := S.min'_mem hS
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨e, _, h⟩ := Finset.mem_image.mp h
      exact h ▸ G.length_pos e
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ e)

/-- **Truncated vertex label.** The center vertex has label zero; every other vertex
has label equal to the cutoff. -/
def label (v : Fin G.vertexCount) (c : ℝ) (w : Fin G.vertexCount) : ℝ := if w = v then 0 else c

/-- **Truncated vertex distance function.** Take the minimum of the cutoff and the length
needed to reach the point from either endpoint, starting with that endpoint's label. -/
def vertexGauge (v : Fin G.vertexCount) (c : ℝ) (hc : 0 ≤ c) (hcL : ∀ e, c ≤ G.length e) :
    Realization G → ℝ :=
  descend (label v c) (fun e t => min c (min (label v c (G.source e) + t.val)
    (label v c (G.target e) + (G.length e - t.val)))) (by
      intro e
      have hs : 0 ≤ label v c (G.target e) := by unfold label; split <;> positivity
      have ht : label v c (G.source e) ≤ c := by unfold label; split <;> first | assumption | rfl
      simp only [left, add_zero, sub_zero]
      have hh : label v c (G.source e) ≤ label v c (G.target e) + G.length e := by
        linarith [hcL e]
      rw [min_eq_left hh, min_eq_right ht]) (by
      intro e
      have hs : 0 ≤ label v c (G.source e) := by unfold label; split <;> positivity
      have ht : label v c (G.target e) ≤ c := by unfold label; split <;> first | assumption | rfl
      simp only [right, sub_self, add_zero]
      have hh : label v c (G.target e) ≤ label v c (G.source e) + G.length e := by
        linarith [hcL e]
      rw [min_eq_right hh, min_eq_right ht])

/-- **Vertex gauge bound.** The change of truncated vertex distance between two points
is at most their infimal path length. -/
theorem vertexGauge_bound (v : Fin G.vertexCount) (c : ℝ) (hc : 0 ≤ c) (hcL : ∀ e, c ≤ G.length e)
    (x y : Realization G) : dist (vertexGauge v c hc hcL x) (vertexGauge v c hc hcL y) ≤
      pathDist x y := by
  apply compare
  intro e s t
  change |min c (min _ _) - min c (min _ _)| ≤ _
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · simpa only [sub_self, abs_zero] using abs_nonneg (s.val - t.val)
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · simp only [add_sub_add_left_eq_sub, le_refl]
  · simp only [add_sub_add_left_eq_sub, sub_sub_sub_cancel_left, abs_sub_comm, le_refl]

/-- **Truncated interior distance function.** Off the distinguished edge this function
is constant. On the edge it is the absolute coordinate difference, capped at a value
not exceeding the distance from the center to either endpoint. -/
def interiorGauge (e : Fin G.edgeCount) (u : ℝ) (c : ℝ) (hl : c ≤ u) (hr : c ≤ G.length e - u)
    (hu : 0 ≤ u) : Realization G → ℝ :=
  descend (fun _ => c) (fun j t => if j = e then min c |t.val - u| else c) (by
    intro j
    by_cases h : j = e
    · subst j
      simp [left, abs_of_nonneg hu, min_eq_left hl]
    · simp [h]) (by
    intro j
    by_cases h : j = e
    · subst j
      simp [right, min_eq_left (hr.trans (le_abs_self _))]
    · simp [h])

/-- **Interior gauge bound.** A truncated distance from an interior coordinate varies
by at most the infimal path length. -/
theorem interiorGauge_bound (e : Fin G.edgeCount) (u c : ℝ) (hl : c ≤ u)
    (hr : c ≤ G.length e - u) (hu : 0 ≤ u) (x y : Realization G) :
    dist (interiorGauge e u c hl hr hu x) (interiorGauge e u c hl hr hu y) ≤ pathDist x y := by
  apply compare
  intro j s t
  change |(if j = e then min c |s.val - u| else c) -
    (if j = e then min c |t.val - u| else c)| ≤ _
  by_cases hj : j = e
  · simp only [ite_eq_left hj]
    refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
    · simpa only [sub_self, abs_zero] using abs_nonneg (s.val - t.val)
    · simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (s.val-u) (t.val-u)
  · simpa only [ite_eq_right hj, sub_self, abs_zero] using abs_nonneg (s.val - t.val)

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization
