/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.HubSide

/-!
# The empty triangle at the entrance to a lens

For clean coefficients the entrance triangle in the sheared frame lies in a horizontal
strip that excludes every exterior point other than the two hubs.
The opposite hub and all local points
are on or beyond the near bridge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model

open Internal.Geometry
open Cslib.Algorithms.Lean.Geometry (triangle_mem_iff_edge_signs)

variable {n : ℕ} {I : Instance} {t : Coeff n} (M : Model t I) (e : Slot n) (s : Bool)

/-- The corner at the end selected by `s` and row selected by `r`. -/
abbrev endPt (r : Bool) := M.idx (corner e r s)

private theorem strip (ht : Clean t) {x : Fin I.1}
    (hx : M.project e x ∈ convexHull ℝ {M.project e (M.endPt e s true),
      M.project e (M.endPt e s false), M.project e (M.apex e s)}) :
    x ∈ M.chain e ∨ ∃ b, x = M.apex e b := by
  let d := (unit n : ℝ)^5
  have hu := unit_pos n
  have hd : 0 < d := by unfold d; positivity
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc (-d) d
  have hc : Convex ℝ S := convex_univ.prod (convex_Icc _ _)
  have he (r : Bool) : M.project e (M.endPt e s r) ∈ S := by
    rw [endPt,M.project_corner]
    exact ⟨Set.mem_univ _,by cases r <;> simp [edgeY, d, neg_le_self hd.le]⟩
  have hh : M.project e (M.apex e s) ∈ S := by
    have hi : Incident e (.inl (hub (pole e s))) := by
      cases s
      · exact .inl rfl
      · exact .inr rfl
    refine ⟨Set.mem_univ _,?_⟩
    simp only [project,apex,Equiv.symm_apply_apply,hub_height t hi,Int.cast_zero,Set.mem_Icc]
    exact ⟨neg_nonpos.mpr hd.le,hd.le⟩
  have hx' := convexHull_min (Set.insert_subset (he true)
    (Set.insert_subset (he false) (Set.singleton_subset_iff.mpr hh))) hc hx
  obtain ⟨p,rfl⟩ := M.idx.surjective x
  by_cases h : mark p = .inr e
  · exact .inl (by simp [chain,h])
  right
  by_cases hi : Incident e p
  · rcases hi with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  have hv : -d ≤ (M.project e (M.idx p)).2 ∧ (M.project e (M.idx p)).2 ≤ d := hx'.2
  simp only [d,project,Equiv.symm_apply_apply,← Int.cast_pow,← Int.cast_neg,Int.cast_le] at hv
  have hy := dy_far ht h hi
  have hp := pow_pos hu 5
  exfalso; omega

/-- In a clean configuration no numbered point lies inside the triangle bounded by
the selected hub and the two corners facing it. -/
theorem entrance (ht : Clean t) :
    Blank (pts I) (M.endPt e s true) (M.endPt e s false) (M.apex e s) := by
  let A := M.endPt e s true
  let B := M.endPt e s false
  let H := M.apex e s
  let D (x) := Orient (pts I) A B x
  have pos {a b x : Fin I.1} (hx : pts I x ∈ interior (convexHull ℝ {pts I a, pts I b, pts I H}))
      (ha : 0 < Orient (pts I) a b H) : 0 < Orient (pts I) a b x ∧ x ≠ H ∧ M.project e x ∈
        convexHull ℝ {M.project e a, M.project e b, M.project e H} := by
    obtain ⟨h₁,h₂,h₃⟩ := (triangle_mem_iff_edge_signs _ _ _ _ ha).2.mp hx
    change 0 < Orient (pts I) b H x at h₂
    have ho : 0 < Orient (M.project e) a b H := by rw [M.project_orient]; exact ha
    refine ⟨h₁,fun h => ?_,(triangle_mem_iff_edge_signs _ _ _ _ ho).1.mpr ?_⟩
    · rw [h,orient_self_mid] at h₂; exact lt_irrefl _ h₂
    · change 0 ≤ Orient (M.project e) a b x ∧ 0 ≤ Orient (M.project e) b H x ∧
        0 ≤ Orient (M.project e) H a x
      simp only [M.project_orient]; exact ⟨h₁.le,h₂.le,h₃.le⟩
  intro x hx
  have hh : Lens.Side (!s) (D H) := M.apex_bridge e s ht (endAt n s) (endAt n s)
  have data : Lens.Side (!s) (D x) ∧ x ≠ H ∧ M.project e x ∈
      convexHull ℝ {M.project e A,M.project e B,M.project e H} := by
    change pts I x ∈ interior (convexHull ℝ {pts I A,pts I B,pts I H}) at hx
    rcases (show s = false ∨ s = true by cases s <;> simp) with hs | hs
    · rw [hs] at hh ⊢
      rw [Set.insert_comm] at hx
      obtain ⟨h₁,h₂,h₃⟩ := pos hx (by rw [orient_swap_ab]; exact neg_pos.mpr hh)
      rw [orient_swap_ab] at h₁
      rw [Set.insert_comm] at h₃
      exact ⟨neg_pos.mp h₁,h₂,h₃⟩
    · rw [hs] at hh ⊢
      exact pos hx hh
  obtain ⟨hd,hn,hq⟩ := data
  rcases M.strip e s ht hq with h | ⟨b,rfl⟩
  · obtain ⟨r,i,rfl⟩ := M.chain_cases e h
    have sig := M.bridge_sign e ht (endAt n s) (endAt n s) r i
    unfold D A B endPt corner at hd
    change Lens.Side (!s) (Orient (pts I) (M.atStep e true (endAt n s))
      (M.atStep e false (endAt n s)) (M.atStep e r i)) at hd
    cases s
    · exact (Fin.zero_le i).not_gt (by simpa [endAt] using sig.1.mp hd)
    · exact (Fin.le_last i).not_gt (by simpa [endAt] using sig.2.mp hd)
  · have hb : Lens.Side (!b) (D (M.apex e b)) := M.apex_bridge e b ht (endAt n s) (endAt n s)
    unfold H at hn
    cases s <;> cases b <;> first | exact hn rfl | exact lt_asymm hb hd

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model
