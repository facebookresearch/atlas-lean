/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Geometry.TwoD

/-!
# Line-separated double stars

An affine functional `L` represents the line `{p | L p = 0}` with its two sides distinguished
by sign. For a finite set of sites with no three collinear and none on the line, the double
star with centres on opposite sides is a plane spanning tree whose root edge is the unique
edge meeting the line.
-/

open EuclideanGeometry SimpleGraph

namespace MathlibExt.Geometry

variable {P : Finset ℝ²}

/-- The double star on `P` with root edge `uv`. When `L` is positive at `u` and negative at `v`,
the spokes join `u` to every other positive site and `v` to every other negative site.

Source: P. Bose, F. Hurtado, E. Rivera-Campo and D. R. Wood, *Partitions of complete geometric
graphs into plane trees*, Computational Geometry 34 (2006), 116–125, Lemma 10 and Figure 6
(author copy, p. 10) (not read; unverified). -/
@[expose] public def lineSeparatedDoubleStar (L : ℝ² →ᵃ[ℝ] ℝ) (u v : P) : SimpleGraph P :=
  fromRel fun x y => (x = u ∧ (y = v ∨ 0 < L y)) ∨ (x = v ∧ L y < 0)

private lemma disjoint_at_site (hP : NonTrilinear (P : Set ℝ²)) {a b c : P}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Disjoint (openSegment ℝ a.val b.val) (openSegment ℝ a.val c.val) := by
  refine Set.disjoint_left.mpr fun p hb hc => ?_
  have hpa : a.val ≠ p := by
    rintro rfl
    exact hab (Subtype.ext (left_mem_openSegment_iff.mp hb))
  have onLine (x : P) (hx : p ∈ openSegment ℝ a.val x.val) : x.val ∈ line[ℝ, a.val, p] := by
    have h : Wbtw ℝ a.val p x.val := by
      rw [Wbtw, affineSegment_eq_segment]
      exact openSegment_subset_segment _ _ _ hx
    exact h.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpa
  apply hP b.property c.property a.property (mt Subtype.ext hbc) (mt Subtype.ext hac.symm)
    (mt Subtype.ext hab.symm)
  exact (collinear_insert_insert_of_mem_affineSpan_pair (onLine b hb) (onLine c hc)).subset
    (by grind)

/-- Let `P` be a finite set of plane points with no three collinear. Suppose `L` vanishes at
none of them, and `u` and `v` are sites on its positive and negative sides respectively.
The line-separated double star is a tree on all of `P`. Every vertex except possibly `u` and
`v` has exactly one neighbour, and distinct edges have disjoint open segments. The root `uv`
is an edge, and an edge meets the zero line of `L` if and only if it is the root. Neither
centre is required to have a spoke.

Source: P. Bose, F. Hurtado, E. Rivera-Campo and D. R. Wood, *Partitions of complete geometric
graphs into plane trees*, Computational Geometry 34 (2006), 116–125, Lemma 10 and Figure 6
(author copy, p. 10) (not read; unverified). -/
public theorem lineSeparatedDoubleStar_spec (hP : NonTrilinear (P : Set ℝ²))
    (L : ℝ² →ᵃ[ℝ] ℝ) (hL : ∀ x : P, L x ≠ 0) (u v : P) (hu : 0 < L u) (hv : L v < 0) :
    let T := lineSeparatedDoubleStar L u v
    T.IsTree ∧
      (∀ x, x ≠ u → x ≠ v → ∃! y, T.Adj x y) ∧
      (∀ a b c d, T.Adj a b → T.Adj c d → s(a, b) ≠ s(c, d) →
        Disjoint (openSegment ℝ a.val b.val) (openSegment ℝ c.val d.val)) ∧
      T.Adj u v ∧
      ∀ a b, T.Adj a b → ((∃ p ∈ segment ℝ a.val b.val, L p = 0) ↔ s(a, b) = s(u, v)) := by
  classical
  intro T
  have huv : u ≠ v := by rintro rfl; exact hu.not_ge hv.le
  have root : T.Adj u v := ⟨huv, .inl (.inl ⟨rfl, .inl rfl⟩)⟩
  have connected : T.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨u, fun x => ?_⟩
    by_cases hxu : x = u
    · exact hxu ▸ Reachable.rfl
    by_cases hxv : x = v
    · exact hxv ▸ root.reachable
    rcases (hL x).lt_or_gt with h | h
    · exact root.reachable.trans (Adj.reachable (show T.Adj v x from
        ⟨Ne.symm hxv, .inl (.inr ⟨rfl, h⟩)⟩))
    · exact Adj.reachable (show T.Adj u x from ⟨Ne.symm hxu, .inl (.inl ⟨rfl, .inr h⟩)⟩)
  have sides (a b : P) (h : T.Adj a b) :
      s(a, b) = s(u, v) ∨ ((a = u ∨ b = u) ∧ 0 < L a ∧ 0 < L b) ∨
        ((a = v ∨ b = v) ∧ L a < 0 ∧ L b < 0) := by
    simp only [T, lineSeparatedDoubleStar, fromRel_adj] at h
    rw [Sym2.eq_iff]
    grind
  have bounds (a b : P) {p : ℝ²} (hp : p ∈ segment ℝ a.val b.val) :
      min (L a) (L b) ≤ L p ∧ L p ≤ max (L a) (L b) := by
    rw [← Set.mem_Icc, ← segment_eq_Icc', ← image_segment]
    exact ⟨p, hp, rfl⟩
  refine ⟨?_, ?_, ?_, root, ?_⟩
  · -- Each edge is accounted for by its endpoint further from u.
    let edge (x : P) := s(x, if x = v ∨ 0 < L x then u else v)
    have cover : T.edgeSet ⊆ edge '' ({u} : Set P)ᶜ := by
      rintro ⟨a, b⟩ hab
      change T.Adj a b at hab
      simp only [T, lineSeparatedDoubleStar, fromRel_adj] at hab
      rcases hab with ⟨hne, (⟨rfl, h⟩ | ⟨rfl, h⟩) | (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩
      · exact ⟨b, hne.symm, by simp [edge, h, Sym2.eq_swap]⟩
      · exact ⟨b, by simp; grind, by simp [edge, hne.symm, h.not_gt, Sym2.eq_swap]⟩
      · exact ⟨a, hne, by simp [edge, h]⟩
      · exact ⟨a, by simp; grind, by simp [edge, hne, h.not_gt]⟩
    refine isTree_iff_connected_and_card.mpr ⟨connected, le_antisymm ?_
      connected.card_vert_le_card_edgeSet_add_one⟩
    calc
      T.edgeSet.ncard + 1 ≤ ({u} : Set P)ᶜ.ncard + 1 :=
        Nat.add_le_add_right ((Set.ncard_le_ncard cover).trans Set.ncard_image_le) _
      _ = Nat.card P := by simpa using Set.ncard_compl_add_ncard ({u} : Set P)
  · intro x hxu hxv
    simp only [T, lineSeparatedDoubleStar, fromRel_adj, hxu, hxv, false_and, false_or]
    rcases (hL x).lt_or_gt with h | h
    · exact ⟨v, by grind, fun y hy => by grind⟩
    · exact ⟨u, by grind, fun y hy => by grind⟩
  · intro a b c d hab hcd hne
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    -- Two edges through p must share the centre on p's side of the line.
    let z := if 0 ≤ L p then u else v
    have incident (x y : P) (h : T.Adj x y) (hx : p ∈ openSegment ℝ x.val y.val) :
        z = x ∨ z = y := by
      have hi := bounds x y (openSegment_subset_segment _ _ _ hx)
      rcases sides x y h with hr | ⟨hz, hx', hy'⟩ | ⟨hz, hx', hy'⟩
      · rw [Sym2.eq_iff] at hr
        unfold z; split <;> grind
      · rw [show z = u from ite_eq_left ((lt_min hx' hy').trans_le hi.1).le]
        exact hz.imp Eq.symm Eq.symm
      · rw [show z = v from ite_eq_right (hi.2.trans_lt (max_lt hx' hy')).not_ge]
        exact hz.imp Eq.symm Eq.symm
    have orient (x y : P) (h : T.Adj x y) (hx : p ∈ openSegment ℝ x.val y.val) :
        ∃ w : P, s(x, y) = s(z, w) ∧ z ≠ w ∧ p ∈ openSegment ℝ z.val w.val := by
      rcases incident x y h hx with hz | hz
      · exact ⟨y, by rw [hz], hz ▸ h.ne, by rw [hz]; exact hx⟩
      · exact ⟨x, by rw [hz, Sym2.eq_swap], by rw [hz]; exact h.ne.symm,
          by rw [hz, openSegment_symm]; exact hx⟩
    obtain ⟨x, hx, hzx, hpx⟩ := orient a b hab hp
    obtain ⟨y, hy, hzy, hpy⟩ := orient c d hcd hq
    have hxy : x ≠ y := by rintro rfl; exact hne (hx.trans hy.symm)
    exact Set.disjoint_left.mp (disjoint_at_site hP hzx hzy hxy) hpx hpy
  · intro a b hab
    constructor
    · rintro ⟨p, hp, hz⟩
      have hi := bounds a b hp
      rw [hz] at hi
      rcases sides a b hab with hr | ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
      · exact hr
      · exact ((lt_min ha hb).not_ge hi.1).elim
      · exact ((max_lt ha hb).not_ge hi.2).elim
    · intro he
      change (0 : ℝ) ∈ L '' segment ℝ a.val b.val
      rw [Sym2.eq_iff] at he
      rw [image_segment, segment_eq_Icc', Set.mem_Icc]
      grind

end MathlibExt.Geometry
