/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Bivalent
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Pairwise distances in the local stars

At a vertex, take a positive radius less than one quarter of every edge length. Two radial
coordinates $s,t$ in this star have distance $|s-t|$ on the same arm and $s+t$ on distinct
arms, including the opposite ends of a loop. Around an interior point, parameters within half
the distance to the nearer endpoint have pairwise distance $|s-t|$.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization
open Set
variable {G : WeightedMultigraph}

private noncomputable def wave (L : ℝ) (a b : Bool) (s : ℝ) : ℝ :=
  let h := if a = b then min s (L - s) else min s (max (s - L) (L / 2 - s))
  if a then h else -h

private theorem wave_lipschitz (L : ℝ) (a b : Bool) : LipschitzWith 1 (wave L a b) := by
  have h₁ : LipschitzWith 1 (fun s => min s (L - s)) := by
    simpa using LipschitzWith.id.min (IsometryEquiv.subLeft L).isometry.lipschitzWith
  have h₂ : LipschitzWith 1 (fun s => min s (max (s - L) (L / 2 - s))) := by
    simpa using LipschitzWith.id.min ((IsometryEquiv.subRight L).isometry.lipschitzWith.max
        (IsometryEquiv.subLeft (L / 2)).isometry.lipschitzWith)
  cases a <;> cases b <;> first | exact h₁ | exact h₂ | exact h₁.neg | exact h₂.neg

private theorem wave_left {L s : ℝ} (hs : s ∈ Icc 0 (L / 4)) (a b : Bool) :
    wave L a b s = if a then s else -s := by
  obtain ⟨hs, hL⟩ := hs
  have h₁ : s ≤ L - s := by linarith
  have h₂ : s ≤ max (s - L) (L / 2 - s) := le_max_of_le_right (by linarith)
  cases a <;> cases b <;> simp [wave, min_eq_left h₁, min_eq_left h₂]

private theorem wave_right {L s : ℝ} (hs : s ∈ Icc 0 (L / 4)) (a b : Bool) :
    wave L a b (L - s) = if b then s else -s := by
  obtain ⟨hs, hL⟩ := hs
  have h₁ : s ≤ L - s := by linarith
  have h₂ : L / 2 - (L - s) ≤ -s := by linarith
  have h₃ : -s ≤ L - s := by linarith
  cases a <;> cases b <;>
    simp [wave, min_eq_right h₁, max_eq_left h₂, min_eq_right h₃]

private def key {v : Fin G.vertexCount} : HalfEdge G v → Fin G.edgeCount ⊕ Fin G.edgeCount
  | .inl i => .inl i.val
  | .inr i => .inr i.val

private theorem key_injective {v : Fin G.vertexCount} : Function.Injective (key (v := v)) := by
  rintro (⟨e,h⟩ | ⟨e,h⟩) (⟨j,k⟩ | ⟨j,k⟩) he <;> simp_all [key]

private noncomputable def signed {v : Fin G.vertexCount} (i : HalfEdge G v) : Realization G → ℝ :=
  let w e := wave (G.length e) (decide (Sum.inl e = key i)) (decide (Sum.inr e = key i))
  descend (fun _ => 0) (fun e s => w e s.val) (fun e => by
    have h : (0 : ℝ) ∈ Icc 0 (G.length e / 4) := ⟨le_rfl, by positivity [G.length_pos e]⟩
    simp [w, left, wave_left h]) (fun e => by
    have h : (0 : ℝ) ∈ Icc 0 (G.length e / 4) := ⟨le_rfl, by positivity [G.length_pos e]⟩
    simpa [w, right] using wave_right h (decide (Sum.inl e = key i)) (decide (Sum.inr e = key i)))

private theorem signed_arm {v : Fin G.vertexCount} (i j : HalfEdge G v) {t : ℝ}
    (ht : t ∈ Icc 0 (G.length j.edge / 4)) :
    signed i (arm v j t) = if j = i then t else -t := by
  obtain ⟨h0, ht⟩ := ht
  have H : ∀ e : Fin G.edgeCount, 0 ≤ G.length e := fun e => (G.length_pos e).le
  have hk : ∀ k : HalfEdge G v, key k = key i ↔ k = i := fun _ => key_injective.eq_iff
  rcases j with ⟨e, he⟩ | ⟨e, he⟩
  · change t ≤ G.length e / 4 at ht
    have hmem : t ∈ Icc 0 (G.length e) := ⟨h0, by linarith [H e]⟩
    rw [arm, chart_eq hmem]
    change wave _ _ _ t = _
    rw [wave_left ⟨h0, ht⟩]
    by_cases h : (Sum.inl ⟨e, he⟩ : HalfEdge G v) = i
    · have heq : Sum.inl e = key i := (hk _).mpr h
      simp [h, heq]
    · have hne : Sum.inl e ≠ key i := fun heq => h ((hk _).mp heq)
      simp [h, hne]
  · change t ≤ G.length e / 4 at ht
    have hmem : G.length e - t ∈ Icc 0 (G.length e) := ⟨by linarith [H e], by linarith⟩
    change signed i (chart e (G.length e - t)) = _
    rw [chart_eq hmem]
    change wave _ _ _ (G.length e - t) = _
    rw [wave_right ⟨h0, ht⟩]
    by_cases h : (Sum.inr ⟨e, he⟩ : HalfEdge G v) = i
    · have heq : Sum.inr e = key i := (hk _).mpr h
      simp [h, heq]
    · have hne : Sum.inr e ≠ key i := fun heq => h ((hk _).mp heq)
      simp [h, hne]

/-- **Exact vertex-star metric.** In a ball of radius less than a quarter of the shortest
edge, two arm coordinates have distance their absolute difference on one arm and their
sum on two distinct arms, including opposite incidences of the same loop. -/
public theorem arm_pair_dist (v : Fin G.vertexCount) {c r : ℝ} (hc : 0 < c)
    (hL : ∀ e, c ≤ G.length e) (hr : r < c / 4) (i j : HalfEdge G v) {s t : ℝ}
    (hs : s ∈ Icc 0 r) (ht : t ∈ Icc 0 r) :
    dist (arm v i s) (arm v j t) = if i = j then |s - t| else s + t := by
  have bound (k : HalfEdge G v) {u : ℝ} (hu : u ∈ Icc 0 r) : u ∈ Icc 0 (G.length k.edge / 4) :=
    ⟨hu.1, by linarith [hu.2, hL k.edge]⟩
  have H := compare (signed i) (fun e s t => by
    change dist (wave (G.length e) _ _ s.val) (wave (G.length e) _ _ t.val) ≤ _
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (wave_lipschitz (G.length e) (decide (Sum.inl e = key i))
        (decide (Sum.inr e = key i))).dist_le_mul s.val t.val) (arm v i s) (arm v j t)
  change dist (signed i (arm v i s)) (signed i (arm v j t)) ≤ dist (arm v i s) (arm v j t) at H
  rw [signed_arm i i (bound i hs), signed_arm i j (bound j ht), Real.dist_eq] at H
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte] at H ⊢
    refine le_antisymm ?_ H
    rcases i with ⟨e,he⟩ | ⟨e,he⟩
    · exact chart_dist_le ⟨hs.1, by linarith [hs.2, hL e]⟩ ⟨ht.1, by linarith [ht.2, hL e]⟩
    · have hm {u : ℝ} (hu : u ∈ Icc 0 r) : G.length e - u ∈ Icc 0 (G.length e) :=
        ⟨by linarith [hu.2, hL e], sub_le_self _ hu.1⟩
      change dist (chart e (G.length e - s)) (chart e (G.length e - t)) ≤ |s - t|
      simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using chart_dist_le (hm hs) (hm ht)
  · simp only [h, Ne.symm h, ↓reduceIte, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg hs.1 ht.1)] at H ⊢
    refine le_antisymm ?_ H
    calc
      _ ≤ dist (arm v i s) (incl (.inl v)) + dist (arm v j t) (incl (.inl v)) :=
        dist_triangle_right ..
      _ = _ := by rw [arm_dist v hc hL hr i hs, arm_dist v hc hL hr j ht]

private noncomputable def clip (L u s : ℝ) :=
  max (-(min s (L - s))) (min (min s (L - s)) (s - u))

private theorem clip_lipschitz (L u : ℝ) : LipschitzWith 1 (clip L u) := by
  have hd := LipschitzWith.id.min (IsometryEquiv.subLeft L).isometry.lipschitzWith
  unfold clip
  simpa using hd.neg.max (hd.min (IsometryEquiv.subRight u).isometry.lipschitzWith)

private theorem clip_interior {L u s : ℝ} (h : |s - u| ≤ min u (L - u) / 2) :
    clip L u s = s - u := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have h₃ := min_le_left u (L - u)
  have h₄ := min_le_right u (L - u)
  have hlo : u - s ≤ min s (L - s) := le_min (by linarith) (by linarith)
  have hhi : s - u ≤ min s (L - s) := le_min (by linarith) (by linarith)
  rw [clip, min_eq_right hhi, max_eq_right (by linarith)]

/-- **Exact metric in an interior chart.** Within half the distance from the center to
the nearer endpoint, any two parameters have metric distance their absolute difference. -/
public theorem interior_pair_dist (e : Fin G.edgeCount) (u : ℝ) {s t : ℝ}
    (hs : |s - u| ≤ min u (G.length e - u) / 2) (ht : |t - u| ≤ min u (G.length e - u) / 2) :
    dist (chart e s) (chart e t) = |s - t| := by
  have within {z : ℝ} (hz : |z - u| ≤ min u (G.length e - u) / 2) : z ∈ Icc 0 (G.length e) := by
    obtain ⟨ha, hb⟩ := abs_le.mp hz
    constructor <;> linarith [min_le_left u (G.length e - u), min_le_right u (G.length e - u)]
  refine le_antisymm (chart_dist_le (within hs) (within ht)) ?_
  let f := descend (G := G) (fun _ => (0 : ℝ))
    (fun j z => if j = e then clip (G.length e) u z.val else 0) (by
      intro j
      by_cases h : j = e <;> simp [h, left, clip, (G.length_pos e).le]) (by
      intro j
      by_cases h : j = e <;> simp [h, right, clip, (G.length_pos e).le])
  have hle := compare f (fun j a b => by
    change |(if j = e then clip _ u a.val else 0) - (if j = e then clip _ u b.val else 0)| ≤ _
    by_cases h : j = e
    · simpa only [ite_eq_left h, Real.dist_eq, NNReal.coe_one, one_mul] using
        (clip_lipschitz (G.length e) u).dist_le_mul a.val b.val
    · simp [h]) (chart e s) (chart e t)
  have eval {z : ℝ} (hz : |z - u| ≤ min u (G.length e - u) / 2) : f (chart e z) = z - u := by
    rw [chart_eq (within hz)]
    change (if e = e then clip (G.length e) u z else 0) = z - u
    simpa only [↓reduceIte] using clip_interior hz
  rw [eval hs, eval ht, Real.dist_eq, sub_sub_sub_cancel_right] at hle
  exact hle

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Realization
