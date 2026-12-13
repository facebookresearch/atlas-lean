/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactification.OnePoint.FourCornerBranches

/-! # Marked fibers and four local branches versus global connections -/

open Set Topology Filter OnePoint FourCorners
noncomputable section
namespace FourCornersTest

-- Opposite vertices give one class, but two distinct side midpoints do not. In particular
-- this is not the quotient by the whole boundary.
private def point (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : square :=
  ⟨(u, v), ⟨⟨(abs_le.mp hu).1, (abs_le.mp hv).1⟩, (abs_le.mp hu).2, (abs_le.mp hv).2⟩⟩

example :
    let v := point 1 1 (by norm_num) (by norm_num)
    let w := point (-1) (-1) (by norm_num) (by norm_num)
    let m := point 1 0 (by norm_num) (by norm_num)
    let n := point (-1) 0 (by norm_num) (by norm_num)
    (⟦v⟧ : Quotient cornerSetoid) = ⟦w⟧ ∧ compactification ⟦w⟧ = ∞ ∧
      (⟦m⟧ : Quotient cornerSetoid) ≠ ⟦n⟧ := by
  intro v w m n
  have hv : v ∉ domain := (not_mem_domain v).mpr (by norm_num [v, point])
  have hw : w ∉ domain := (not_mem_domain w).mpr (by norm_num [w, point])
  refine ⟨Quotient.sound (Or.inr ⟨hv, hw⟩), (compactification_mk w).trans (collapse_vertex hw), ?_⟩
  intro he
  have eq : collapse m = collapse n := congrArg compactification he
  rcases (fibers m n).mp eq with eq | hm
  · have bad := congrArg (fun z : square => z.val.1) eq
    norm_num [m, n, point] at bad
  · exact hm.1 ((mem_domain m).mpr (by norm_num [m, point]))

-- No neighborhood small enough to fit in the half-collar is path-connected after puncturing.
-- It need not be a basis member. The argument uses two different marked branches.
example (U : Set (OnePoint domain)) (hu : U ∈ 𝓝 ∞) (sub : U ⊆ collar (1/2)) :
    ¬ IsPathConnected (U \ {∞}) := by
  let a : ℝ := 1/2
  have ha : 0 < a := by norm_num [a]
  have h1 : a < 1 := by norm_num [a]
  obtain ⟨p, pu, pb⟩ := meets_branches hu ha h1 (true, true)
  obtain ⟨q, qu, qb⟩ := meets_branches hu ha h1 (true, false)
  have w (s : Bool × Bool) : branch a s ⊆ collar a \ {∞} := union_branches a ▸ subset_iUnion _ s
  intro h
  have p' : p ∈ U \ {∞} := ⟨pu, (w _ pb).2⟩
  have q' : q ∈ U \ {∞} := ⟨qu, (w _ qb).2⟩
  have eq := component_branch ha h1 pb
  have bad := h.subset_pathComponentIn p' (sdiff_subset_sdiff_left sub) q'
  rw [eq] at bad
  have hn : (true, true) ≠ (true, false) := by decide
  exact Set.disjoint_left.mp (disjoint_branches ha.le hn) bad qb

-- The puncture of the entire compactification is nevertheless path connected. Its finite
-- part is the union of two convex strips meeting at the origin.
example : IsPathConnected (({∞} : Set (OnePoint domain))ᶜ) := by
  let A := Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let B := Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have ha : IsPathConnected A := ((convex_Ioo _ _).prod (convex_Icc _ _)).isPathConnected
    ⟨(0, 0), by norm_num [A, mem_prod, mem_Ioo, mem_Icc]⟩
  have hb : IsPathConnected B := ((convex_Icc _ _).prod (convex_Ioo _ _)).isPathConnected
    ⟨(0, 0), by norm_num [B, mem_prod, mem_Ioo, mem_Icc]⟩
  have hc := ha.union hb ⟨(0, 0), by norm_num [A, mem_prod, mem_Ioo, mem_Icc],
    by norm_num [B, mem_prod, mem_Ioo, mem_Icc]⟩
  have sub : A ∪ B ⊆ square := by
    rintro ⟨u, v⟩ (h | h)
    · exact ⟨⟨h.1.1.le, h.2.1⟩, h.1.2.le, h.2.2⟩
    · exact ⟨⟨h.1.1, h.2.1.le⟩, h.1.2, h.2.2.le⟩
  have d : IsPathConnected domain := by
    convert hc.preimage_coe sub using 1
    ext p; change min |p.val.1| |p.val.2| < 1 ↔ _
    simp only [min_lt_iff, abs_lt, mem_preimage, mem_union, A, B, mem_prod, mem_Icc, mem_Ioo]
    have b := abs_bounds p
    exact ⟨fun h => h.elim (fun v => Or.inl ⟨v, abs_le.mp b.2⟩)
      (fun v => Or.inr ⟨abs_le.mp b.1, v⟩),
      fun h => h.elim (Or.inl ∘ And.left) (Or.inr ∘ And.right)⟩
  have := isPathConnected_iff_pathConnectedSpace.mp d
  rw [OnePoint.compl_infty]; exact (isPathConnected_range OnePoint.continuous_coe)

end FourCornersTest
