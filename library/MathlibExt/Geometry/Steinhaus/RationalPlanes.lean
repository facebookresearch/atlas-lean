/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.LowerCenters
import Mathlib.Tactic.FieldSimp

/-!
# Rational planes and choices with full support

Two different points determine both their rational plane and the union of
supports of its parameters. For a grid with nonzero direction of integer
squared length, avoid the previous centers outside the plane, once for each
deleted generator and once for each of the finitely many points with the
current support.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

local notation "cj" => starRingEnd ℂ

variable {v u x y : ℂ} {s : Finset ℂ} {S : Set ℂ}

/-- The union of the supports of a plane's offset and direction. -/
@[expose] public def planeSupport (v u : ℂ) : Finset ℂ := support v ∪ support u

/-- Every point of the rational plane is supported on the union of
supports of its parameters. -/
public theorem support_subset_of_plane (hx : x ∈ plane v u) : support x ⊆ planeSupport v u := by
  obtain ⟨r, hr, rfl⟩ := hx
  apply mem_finsetField.mp
  exact add_mem (mem_finsetField.mpr Finset.subset_union_left)
    (mul_mem (mem_finsetField.mpr Finset.subset_union_right) (rationalGrid_le_supportField _ hr))

/-- The union of the supports of two distinct points of a rational plane
equals the union of the supports of its parameters. -/
public theorem planeSupport_pair (hx : x ∈ plane v u) (hy : y ∈ plane v u) (hne : x ≠ y) :
    planeSupport v u = support x ∪ support y := by
  refine Finset.Subset.antisymm ?_
    (Finset.union_subset (support_subset_of_plane hx) (support_subset_of_plane hy))
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  have hab : a - b ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    exact hne (hxa.symm.trans hyb)
  let F := supportField ↑(support x ∪ support y)
  have hxf : x ∈ F := mem_finsetField.mpr Finset.subset_union_left
  have hyf : y ∈ F := mem_finsetField.mpr Finset.subset_union_right
  have hu : u ∈ F := by
    have he : u = (x - y) / (a - b) := by
      rw [← hxa, ← hyb, add_sub_add_left_eq_sub, ← mul_sub, mul_div_cancel_right₀ _ hab]
    rw [he]
    exact div_mem (sub_mem hxf hyf) (rationalGrid_le_supportField _ (sub_mem ha hb))
  have hv : v ∈ F := by
    rw [show v = x - u * a by rw [← hxa, add_sub_cancel_right]]
    exact sub_mem hxf (mul_mem hu (rationalGrid_le_supportField _ ha))
  exact Finset.union_subset (mem_finsetField.mp hv) (mem_finsetField.mp hu)

/-- For distinct points `x` and `y` in a rational plane, the same plane
has offset `x` and direction `y - x`. -/
public theorem plane_pair (hx : x ∈ plane v u) (hy : y ∈ plane v u) (hne : x ≠ y) :
    plane v u = plane x (y - x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have hba : b - a ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    exact hne rfl
  apply Set.Subset.antisymm
  · rintro _ ⟨r, hr, rfl⟩
    refine ⟨_, div_mem (sub_mem hr ha) (sub_mem hb ha), ?_⟩
    field_simp
    ring
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, add_mem ha (mul_mem (sub_mem hb ha) hr), by ring⟩

/-- Points of a plane with unit direction have squared distance in
the rational grid field. -/
public theorem plane_distance (hu : u * cj u = 1) (hx : x ∈ plane v u) (hy : y ∈ plane v u) :
    (x - y) * cj (x - y) ∈ rationalGrid := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [add_sub_add_left_eq_sub, ← mul_sub, map_mul, mul_mul_mul_comm, hu, one_mul]
  exact mul_mem (sub_mem ha hb) (conj_rationalGrid (sub_mem ha hb))

private theorem all_erasures (hS : Separated S) (hu : u ≠ 0) {n : ℤ} (hn : u * cj u = n)
    (hs : planeSupport v u = s) :
    Filter.Eventually (fun z => ∀ b ∈ s, v + u * grid z ∉ supportField ↑(s.erase b) ∧
      ∀ y ∈ S, y ∈ supportField ↑(s.erase b) → y ∉ plane v u →
        (v + u * grid z - y) * cj (v + u * grid z - y) ∉ rationalGrid) gridFilter := by
  apply (Filter.eventually_all_finset s).mpr
  intro b hb
  apply avoid_supportField hS hu hn
  rintro ⟨hv, hu'⟩
  have h : planeSupport v u ⊆ s.erase b :=
    Finset.union_subset (mem_finsetField.mp hv) (mem_finsetField.mp hu')
  rw [hs] at h
  exact Finset.notMem_erase b s (h hb)

/-- Suppose a grid has nonzero direction of integer squared length and parameter
support `s`. Let `S` be separated with point supports of size at most `s.card`
and only finitely many points of support exactly `s`. Some grid point has
support `s` and has squared distance outside the rational grid field to every
point of `S` outside this plane. -/
public theorem grid_choice (hS : Separated S) (hu : u ≠ 0) {n : ℤ} (hn : u * cj u = n)
    (hs : planeSupport v u = s) (hsize : ∀ y ∈ S, (support y).card ≤ s.card)
    (hf : {y ∈ S | support y = s}.Finite) :
    ∃ z, support (v + u * grid z) = s ∧ ∀ y ∈ S, y ∉ plane v u →
      (v + u * grid z - y) * cj (v + u * grid z - y) ∉ rationalGrid := by
  have ht : Filter.Eventually (fun z => ∀ y ∈ {y ∈ S | support y = s}, y ∉ plane v u →
      (v + u * grid z - y) * cj (v + u * grid z - y) ∉ rationalGrid) gridFilter := by
    apply (Filter.eventually_all_finite hf).mpr
    intro y _
    by_cases hy : y ∈ plane v u
    · exact Filter.Eventually.of_forall fun _ h => (h hy).elim
    exact (avoid_center hu (by rw [hn]; exact intCast_mem _ _) hy).mono fun _ h _ => h
  have h := (all_erasures hS hu hn hs).and ht
  rw [gridFilter, Filter.eventually_curry_iff] at h
  obtain ⟨i, hi⟩ := h.exists
  obtain ⟨j, he, ht'⟩ := hi.exists
  let x := v + u * grid (i, j)
  have hx : support x = s := by
    have hsub : support x ⊆ s := hs ▸ support_subset_of_plane (v := v) (u := u)
      ⟨_, grid_mem (i, j), rfl⟩
    refine Finset.Subset.antisymm hsub fun b hb => ?_
    by_contra hn'
    exact (he b hb).1 (mem_finsetField.mpr (Finset.subset_erase.mpr ⟨hsub, hn'⟩))
  refine ⟨(i, j), hx, fun y hy hp hr => ?_⟩
  have hc := comparable_supports (x := x) hr
  rw [hx] at hc
  by_cases hsub : s ⊆ support y
  · exact ht' y ⟨hy, (Finset.eq_of_subset_of_card_le hsub (hsize y hy)).symm⟩ hp hr
  obtain ⟨b, hb, hby⟩ := Finset.not_subset.mp hsub
  have hy' := mem_finsetField.mpr (Finset.subset_erase.mpr ⟨hc.resolve_left hsub, hby⟩)
  exact (he b hb).2 y hy hy' hp hr

end MathlibExt.Geometry.Steinhaus
