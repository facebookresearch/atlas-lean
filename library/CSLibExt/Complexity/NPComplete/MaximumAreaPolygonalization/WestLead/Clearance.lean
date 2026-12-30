/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.BundleGraph

/-!
# Clearance of the horizontal lead to the first west pin
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Lanes Tiles
open PartitionIntoCliquesCubicPlanar.Hardness (realPt)

private theorem ink_sides {m k : ℕ} {l : Multiset Stamp} {x : ℤ} {a c : Z}
    (h : ∀ s ∈ l, district m k s) (he : Ink l (x, 1702500) a c)
    (ha : a ≠ (x - 1000, 0)) (hc : c ≠ (x - 1000, 0))
    (ha' : a ≠ (x + 10000, 0)) (hc' : c ≠ (x + 10000, 0)) :
    (0 < a.2 ∧ 0 < c.2) ∨ (a.2 < 0 ∧ c.2 < 0) ∨
      (x + 10000 ≤ a.1 ∧ x + 10000 ≤ c.1 ∧ (x + 10000 < a.1 ∨ x + 10000 < c.1)) := by
  obtain ⟨s, hs, u, w, hu, rfl, rfl⟩ := he
  obtain ⟨_, _, hcol, _, hwest⟩ := h s hs
  have ht := checked (s.part.shape, .east)
  simp only [check, geometry, Bool.and_eq_true] at ht
  have hall := ht.1.1.1.1.1.2
  rw [show tile (s.part.shape, .east) = piece s.part.shape by
    simp [tile, show rot .east = id from rfl, List.map_id_fun]] at hall
  have hf : fits (u, w) = true := by
    rcases hu with hu | hu
    · exact List.all_eq_true.mp hall _ hu
    · simpa [fits, and_left_comm, or_comm] using List.all_eq_true.mp hall _ hu
  simp only [fits, decide_eq_true_eq, max_le_iff, max_lt_iff, abs_le, abs_lt] at hf
  rcases hcol.eq_or_lt with hzero | hpos
  · obtain ⟨hr, hp, hrow | hrow⟩ := hwest hzero.symm
    · left
      -- The two exceptions become the old marker and the exit under the south rotation.
      let good := fun p : Z => p.1 < 2500 ∨ p = (2500, -1000) ∨ p = (2500, 10000)
      have pin : ∀ e ∈ arcs (piece .d1), good e.1 ∧ good e.2 := by
        unfold good
        decide +kernel
      rw [hp] at hu
      have hg : good u ∧ good w := hu.elim (pin _) (fun h => (pin _ h).symm)
      simp only [good, Pose.put, vector, hr, rot, hrow, ← hzero, Prod.fst_add, Prod.snd_add,
        ne_eq, Prod.ext_iff] at hg ha hc ha' hc' ⊢
      omega
    · right; left
      simp only [Pose.put, vector, hr, rot, Prod.snd_add]
      omega
  · right; right
    simp only [Pose.put, vector, Prod.fst_add]
    cases s.pose.spin <;> simp only [rot] <;> omega

/-- For shares in the district placed at offset `(x, 1702500)`, a template segment with
neither endpoint at the marker `(x - 1000, 0)` or exit `(x + 10000, 0)` misses the closed
horizontal segment from `(y, 0)` to the exit for every integer `y ≤ x + 10000`. -/
theorem west_lead_disjoint {m k : ℕ} {l : Multiset Stamp} {x y : ℤ} {a c : Z}
    (hy : y ≤ x + 10000) (h : ∀ s ∈ l, district m k s) (he : Ink l (x, 1702500) a c)
    (ha : a ≠ (x - 1000, 0)) (hc : c ≠ (x - 1000, 0))
    (ha' : a ≠ (x + 10000, 0)) (hc' : c ≠ (x + 10000, 0)) :
    Disjoint (trace ((y, 0), (x + 10000, 0))) (trace (a, c)) := by
  apply Set.disjoint_left.mpr
  intro z hz hez
  have hz' : z.1 ≤ ((x + 10000 : ℤ) : ℝ) ∧ z.2 = 0 := by
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
    have hle : (y : ℝ) ≤ ((x + 10000 : ℤ) : ℝ) := by exact_mod_cast hy
    exact ⟨(segment_subset_Icc hle ⟨s, t, hs, ht, hst, rfl⟩).2, by simp [pt, realPt]⟩
  have cross : min a.2 c.2 ≤ 0 ∧ 0 ≤ max a.2 c.2 := by
    have hmem : (0 : ℝ) ∈ segment ℝ (a.2 : ℝ) (c.2 : ℝ) := by
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hez
      exact ⟨s, t, hs, ht, hst, hz'.2⟩
    rw [segment_eq_Icc', Set.mem_Icc] at hmem
    exact_mod_cast hmem
  rcases ink_sides h he ha hc ha' hc' with habove | hbelow | ⟨ha₁, hc₁, hi⟩
  · omega
  · omega
  -- At the right boundary a meeting could only occur at an endpoint.
  have ne (p : Z) (hp : x + 10000 ≤ p.1) (hp' : p ≠ (x + 10000, 0)) : pt p ≠ z := by
    rintro rfl
    simp only [pt, realPt, Int.cast_le, Int.cast_eq_zero] at hz'
    exact hp' (Prod.ext (le_antisymm hz'.1 hp) hz'.2)
  obtain ⟨s, t, hs, ht, hst, rfl⟩ :=
    mem_openSegment_of_ne_left_right (ne a ha₁ ha') (ne c hc₁ hc') hez
  apply hz'.1.not_gt
  change ((x + 10000 : ℤ) : ℝ) < s • (a.1 : ℝ) + t • (c.1 : ℝ)
  rw [← Convex.combo_self hst ((x + 10000 : ℤ) : ℝ)]
  rcases hi with hi | hi
  · apply add_lt_add_of_lt_of_le <;> gcongr
  · apply add_lt_add_of_le_of_lt <;> gcongr

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
