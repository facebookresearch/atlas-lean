/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Charts
import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Components

/-!
# Interior valence

Inside half the distance to the nearer endpoint, the two parameter directions form disjoint
arms. The truncated interior distance rules out any other edge or any vertex in the ball.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization

open Set
variable {G : WeightedMultigraph} {e : Fin G.edgeCount}

private theorem gauge_le (u : EdgeInterval G e) {c : ℝ} (hc : 0 ≤ c) (hl : c ≤ u.val)
    (hr : c ≤ G.length e - u.val) (y : Realization G) :
    interiorGauge e u.val c hl hr u.property.1 y ≤ dist y (incl (.inr ⟨e, u⟩)) := by
  let f := interiorGauge e u.val c hl hr u.property.1
  have hx : f (incl (.inr ⟨e, u⟩)) = 0 := by
    change (if e = e then min c |u.val - u.val| else c) = 0
    simp [hc]
  calc
    _ ≤ |f y| := le_abs_self _
    _ = dist (f y) (f (incl (.inr ⟨e, u⟩))) := by rw [hx, Real.dist_eq, sub_zero]
    _ ≤ _ := interiorGauge_bound ..

private theorem radial_eq (u : EdgeInterval G e) {c t : ℝ} (hc : 0 ≤ c) (hl : c ≤ u.val)
    (hr : c ≤ G.length e - u.val) (ht : t ∈ Icc 0 (G.length e)) (h : |t - u.val| ≤ c) :
    dist (chart e t) (incl (.inr ⟨e, u⟩)) = |t - u.val| := by
  rw [chart_eq ht]
  refine le_antisymm (pathDist_le (segment e ⟨t, ht⟩ u)) ?_
  have hb := gauge_le u hc hl hr (incl (.inr ⟨e, ⟨t, ht⟩⟩))
  change (if e = e then min c |t - u.val| else c) ≤ _ at hb
  simpa only [ite_true, ↓reduceIte, min_eq_right h] using hb

private def offset (u : ℝ) : Bool → ℝ → ℝ
  | false, t => u - t
  | true, t => u + t

/-- **Valence inside an edge.** Every strictly interior point of an edge has valence two,
including when the endpoints of that edge are glued to the same vertex. -/
public theorem interior_valence (e : Fin G.edgeCount) (u : EdgeInterval G e)
    (hu : 0 < u.val) (hu' : u.val < G.length e) : HasValence _ (incl (.inr ⟨e, u⟩)) 2 := by
  let c := min u.val (G.length e - u.val)
  have hc : 0 < c := lt_min hu (sub_pos.mpr hu')
  have hl : c ≤ u.val := min_le_left ..
  have hr : c ≤ G.length e - u.val := min_le_right ..
  refine ⟨c / 2, half_pos hc, fun r h0 hsmall => ?_⟩
  have hrc : r < c := hsmall.trans (half_lt_self hc)
  let f (b : Bool) (t : ℝ) := chart e (offset u.val b t)
  have bounds (b : Bool) {t : ℝ} (ht : t ∈ Icc 0 r) : offset u.val b t ∈ Ioo 0 (G.length e) := by
    obtain ⟨ht₁, ht₂⟩ := ht
    cases b <;> constructor <;> dsimp [offset] <;> linarith
  have habs (b : Bool) {t : ℝ} (ht : 0 ≤ t) : |offset u.val b t - u.val| = t := by
    cases b <;> simp [offset, ht]
  rw [← show Nat.card Bool = 2 by simp]
  apply count_star (incl (.inr ⟨e, u⟩)) h0 f
  · intro b
    cases b
    · exact (chart_continuous e).comp (continuous_const.sub continuous_id)
    · exact (chart_continuous e).comp (continuous_const.add continuous_id)
  · intro b t ht
    have hb := bounds b ht
    exact (radial_eq u hc.le hl hr ⟨hb.1.le, hb.2.le⟩
      ((habs b ht.1).trans_le (ht.2.trans hrc.le))).trans (habs b ht.1)
  · intro i j s t hs ht h
    have he := congrArg Prod.snd (chart_unique (bounds i ⟨hs.1.le, hs.2.le⟩)
      (bounds j ⟨ht.1.le, ht.2.le⟩) h)
    rcases hs with ⟨hs, _⟩
    rcases ht with ⟨ht, _⟩
    cases i <;> cases j <;> first | rfl | (dsimp [offset] at he; linarith)
  · intro y hy
    have hg := (gauge_le u hc.le hl hr y).trans_lt (Metric.mem_ball.mp hy.1)
    rcases cases_point y with ⟨v, rfl⟩ | ⟨j, s, _, _, rfl⟩
    · change c < r at hg
      exact (hrc.asymm hg).elim
    · change (if j = e then min c |s.val - u.val| else c) < r at hg
      split at hg
      next hje =>
        subst j
        have hlt := (min_lt_iff.mp hg).resolve_left hrc.not_gt
        have heq : chart e s.val = incl (.inr ⟨e, s⟩) := chart_eq s.property
        rcases lt_trichotomy s.val u.val with h | h | h
        · refine ⟨false, u.val - s.val, ⟨sub_pos.mpr h, ?_⟩, ?_⟩
          · rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr h)] at hlt
          · simpa [f, offset] using heq
        · exact (hy.2 (congrArg (fun z => incl (.inr ⟨e, z⟩)) (Subtype.ext h))).elim
        · refine ⟨true, s.val - u.val, ⟨sub_pos.mpr h, ?_⟩, ?_⟩
          · rwa [abs_of_pos (sub_pos.mpr h)] at hlt
          · simpa [f, offset] using heq
      next => exact (hrc.asymm hg).elim

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization
