/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.ClosestPair
public import CSLibExt.Algorithms.Lean.Geometry.HalfPlaneIntersection
public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import MathlibExt.Geometry.PolygonTriangulation

/-!
# Inward-facing vertex π-floodlights

The half-plane is specified by its outward normal and offset. The local tests use
Euclidean disks with positive squared radius. Visibility also tests the entire closed
segment from the source to the illuminated point.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.VertexFloodlight

open Filter Set
open scoped Topology
open MathlibExt.Geometry.PolygonTriangulation (IsPolygonRegion)
open MathlibExt.Geometry.SegmentVisibilityShared (edge)

private theorem value_add_smul (H : ClosedHalfPlane) (c d : ℝ × ℝ) (t : ℝ) :
    H.value (c + t • d) = H.value c + t * H.value d := by
  simp [ClosedHalfPlane.value]
  ring

private theorem value_nonpos_iff {H K : ClosedHalfPlane}
    (le : ∀ d, H.value d ≤ 0 → K.value d ≤ 0) (d : ℝ × ℝ) :
    H.value d ≤ 0 ↔ K.value d ≤ 0 := by
  refine ⟨le d, fun hd => ?_⟩
  have hn : 0 < K.value K.normal := by
    have h := K.normal_ne_zero
    simp only [ClosedHalfPlane.value, ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      not_and_or] at h ⊢
    rcases h with h | h <;> nlinarith [sq_pos_of_ne_zero h]
  have hp : 0 < H.value K.normal := lt_of_not_ge fun h => hn.not_ge (le _ h)
  by_contra! h
  let x := H.value d • K.normal + (-H.value K.normal) • d
  have calcValue (L : ClosedHalfPlane) :
      L.value x = H.value d * L.value K.normal - H.value K.normal * L.value d := by
    simp [x, ClosedHalfPlane.value]
    ring
  have hx := le x (by rw [calcValue]; exact le_of_eq (by ring))
  rw [calcValue] at hx
  exact (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hp.le hd).trans_lt
    (mul_pos h hn))).not_ge hx

/-- Suppose two closed half-planes have the same point on their boundary. If the first
lies locally inside a set at that point and the second locally contains the set there,
they are the same half-plane. The disks may have different squared radii. -/
theorem carrier_eq_of_local_inclusions {P : Set (ℝ × ℝ)} {c : ℝ × ℝ} {H K : ClosedHalfPlane}
    (hH : c ∈ H.boundary) (hK : c ∈ K.boundary)
    (hin : ∃ r > 0, H.carrier ∩ {x | dist2 x c < r} ⊆ P)
    (hout : ∃ s > 0, P ∩ {x | dist2 x c < s} ⊆ K.carrier) :
    H.carrier = K.carrier := by
  obtain ⟨r, hr, hi⟩ := hin
  obtain ⟨s, hs, ho⟩ := hout
  change H.value c = H.offset at hH
  change K.value c = K.offset at hK
  have le (d) (hd : H.value d ≤ 0) : K.value d ≤ 0 := by
    have hc : Continuous (fun t : ℝ => dist2 (c + t • d) c) := by unfold dist2; fun_prop
    have h0 : dist2 (c + (0 : ℝ) • d) c < min r s := by
      simpa [dist2] using lt_min hr hs
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, dist2 (c + t • d) c < min r s :=
      hc.continuousWithinAt.eventually (eventually_lt_nhds h0)
    have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, htr, hts⟩ := (pos.and (he.mono fun _ h => lt_min_iff.mp h)).exists
    have hm : c + t • d ∈ H.carrier := by
      change H.value _ ≤ H.offset
      rw [value_add_smul, hH]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hd)
    have hk : K.value (c + t • d) ≤ K.offset := ho ⟨hi ⟨hm, htr⟩, hts⟩
    rw [value_add_smul, hK, add_le_iff_nonpos_right] at hk
    exact nonpos_of_mul_nonpos_right hk ht
  ext x
  have eq (L : ClosedHalfPlane) : L.value (x - c) = L.value x - L.value c := by
    simp [ClosedHalfPlane.value]
    ring
  simpa only [ClosedHalfPlane.carrier, mem_ofPred_eq, eq, hH, hK, sub_nonpos] using
    value_nonpos_iff le (x - c)

variable {n : ℕ} (v : Fin n → ℝ × ℝ) (P : Set (ℝ × ℝ)) (i : Fin n) (H : ClosedHalfPlane)

/-- The turn at a vertex multiplied by twice the signed area of the polygon. The sign
convention of `MonotonePolygons.IsReflexVertex` takes negative values for reflex turns,
positive values for strictly convex turns and zero for a straight angle. -/
noncomputable def signedTurn : ℝ :=
  (∑ j, cross (v j) (v (finRotate n j))) *
    cross (v i - v ((finRotate n).symm i)) (v (finRotate n i) - v i)

/-- The same orientation test expressed with the segment-intersection predicate's
`direction`, based at the vertex and applied to its two neighbours in cyclic order. -/
theorem signedTurn_eq_direction :
    signedTurn v i = (∑ j, cross (v j) (v (finRotate n j))) *
      direction (v i) (v ((finRotate n).symm i)) (v (finRotate n i)) := by
  unfold signedTurn direction
  congr 1
  simp only [cross_apply, Prod.fst_sub, Prod.snd_sub]
  ring

/-- A closed half-plane through `c` illuminates `p` in `P` if the point lies in both sets
and the whole segment from `c` to `p` lies in `P`. This test allows the boundary. -/
def Illuminates (c p : ℝ × ℝ) : Prop :=
  c ∈ H.boundary ∧ p ∈ P ∧ p ∈ H.carrier ∧ segment ℝ c p ⊆ P

/-- An inward-facing vertex π-floodlight for the simple polygon region `P` has its
boundary through `v i`. Inside some disk about that vertex, the half-plane lies in the
polygon at a reflex turn and contains the polygon at a convex turn. At a straight turn
both inclusions hold. The number `r` is the squared radius.

Source: [The Open Problems Project, problem 23](https://topp.openproblem.net/p23),
entry revision of 26 December 2026: the statement, with the definitions of inward-facing
and edge-aligned floodlights (not read; unverified). -/
def IsInwardFacing : Prop :=
  IsPolygonRegion v P ∧ v i ∈ H.boundary ∧ ∃ r > 0,
    (signedTurn v i ≤ 0 → H.carrier ∩ {x | dist2 x (v i) < r} ⊆ P) ∧
    (0 ≤ signedTurn v i → P ∩ {x | dist2 x (v i) < r} ⊆ H.carrier)

/-- At a straight vertex of a simple polygon region, a half-plane through the vertex
faces inward exactly when it agrees with the region on some disk about the vertex. -/
theorem isInwardFacing_iff_of_signedTurn_eq_zero (hP : IsPolygonRegion v P)
    (hH : v i ∈ H.boundary) (ht : signedTurn v i = 0) :
    IsInwardFacing v P i H ↔
      ∃ r > 0, H.carrier ∩ {x | dist2 x (v i) < r} = P ∩ {x | dist2 x (v i) < r} := by
  constructor
  · rintro ⟨_, _, r, hr, hin, hout⟩
    exact ⟨r, hr, Subset.antisymm (fun _ h => ⟨hin ht.le h, h.2⟩)
      (fun _ h => ⟨hout ht.ge h, h.2⟩)⟩
  · rintro ⟨r, hr, he⟩
    refine ⟨hP, hH, r, hr, fun _ => ?_, fun _ => ?_⟩
    · rw [he]
      exact inter_subset_left
    · rw [← he]
      exact inter_subset_left

/-- Two inward-facing lights at the same straight vertex cover the same half-plane,
even when their normals are scaled differently. -/
theorem carrier_eq_of_signedTurn_eq_zero {K : ClosedHalfPlane} (ht : signedTurn v i = 0)
    (h : IsInwardFacing v P i H) (k : IsInwardFacing v P i K) : H.carrier = K.carrier := by
  obtain ⟨_, hH, r, hr, hi, _⟩ := h
  obtain ⟨_, hK, s, hs, _, ho⟩ := k
  exact carrier_eq_of_local_inclusions hH hK ⟨r, hr, hi ht.le⟩ ⟨s, hs, ho ht.ge⟩

/-- An edge-aligned light faces inward. At a reflex vertex its boundary line must also
contain the incoming or outgoing edge. At other vertices there is no extra condition. -/
def IsEdgeAligned : Prop :=
  IsInwardFacing v P i H ∧ (signedTurn v i < 0 →
    ∃ j, (j = i ∨ finRotate n j = i) ∧ edge v j ⊆ H.boundary)

/-- A family with at most one light per vertex illuminates a simple polygon region when
all installed lights face inward and every point of the region, including its boundary,
is illuminated by an installed light. No edge alignment is required. -/
def IlluminatesPolygon (lights : Fin n → Option ClosedHalfPlane) : Prop :=
  IsPolygonRegion v P ∧ (∀ j L, lights j = some L → IsInwardFacing v P j L) ∧
    ∀ p ∈ P, ∃ j L, lights j = some L ∧ Illuminates P L (v j) p

end Cslib.Algorithms.Lean.Geometry.VertexFloodlight
