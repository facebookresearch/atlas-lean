/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Intersections
public import MathlibExt.Geometry.MotionIncidences.CommonNeighbors
import MathlibExt.Geometry.MotionIncidences.SkewDirectrices

/-!
# A cutoff on concurrent lines

Keep intersections of distinct projective lines incident to at most a
given number of lines of the ambient family. The cutoff is tested at any
nonzero representative of the intersection point.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "Poly" => MvPolynomial (Fin 4) ℝ

/-- Lines of a finite family containing the vector `x`. -/
@[expose] public noncomputable def starAt (S : Finset Line) (x : V) : Finset Line := by
  classical
  exact S.filter fun L => x ∈ L.val

/-- Two distinct lines meet at a point incident to at most `k` lines of `S`. -/
@[expose] public def LightMeet (S : Finset Line) (k : ℕ) (A B : Line) : Prop :=
  A ≠ B ∧ ∃ x ∈ A.val ⊓ B.val, x ≠ 0 ∧ (starAt S x).card ≤ k

variable {S T : Finset Line} {A B L : Line} {x : V} {k d : ℕ} {F : Poly}

/-- A line of a star is a member of the family containing its center. -/
public theorem mem_starAt : L ∈ starAt S x ↔ L ∈ S ∧ x ∈ L.val := by
  classical
  exact Finset.mem_filter

/-- A light intersection is a projective intersection. -/
public theorem LightMeet.meet (h : LightMeet S k A B) : ¬Disjoint A.val B.val := by
  obtain ⟨_, x, hx, hn, _⟩ := h
  exact fun e => hn (Submodule.disjoint_def.mp e _ hx.1 hx.2)

/-- Every nonzero representative of a light intersection has star size
at most the same cutoff. -/
public theorem LightMeet.small (h : LightMeet S k A B)
    (hx : x ∈ A.val ⊓ B.val) (hn : x ≠ 0) : (starAt S x).card ≤ k := by
  obtain ⟨hne, y, hy, _, h⟩ := h
  apply le_trans _ h
  apply Finset.card_le_card
  intro L hL
  obtain ⟨hl, hu⟩ := mem_starAt.mp hL
  exact mem_starAt.mpr ⟨hl, contains_intersection hne hx hn hu hy⟩

/-- In any subfamily of the ambient family, at most `k` light neighbors
of a given line contain a fixed nonzero vector on it. -/
public theorem light_neighbors_through (ht : T ⊆ S) (hx : x ∈ A.val) (hn : x ≠ 0)
    (k : ℕ) [DecidableEq Line] :
    (neighbors T (LightMeet S k) A ∩ starAt T x).card ≤ k := by
  by_cases e : (neighbors T (LightMeet S k) A ∩ starAt T x).Nonempty
  · obtain ⟨L, hL⟩ := e
    obtain ⟨hl, hy⟩ := Finset.mem_inter.mp hL
    have hs := (mem_neighbors.mp hl).2.small (x := x) ⟨hx, (mem_starAt.mp hy).2⟩ hn
    refine le_trans (Finset.card_le_card ?_) hs
    intro M hm
    obtain ⟨hm₁, hm₂⟩ := mem_starAt.mp (Finset.mem_inter.mp hm).2
    exact mem_starAt.mpr ⟨ht hm₁, hm₂⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp e, Finset.card_empty]
    exact Nat.zero_le _

/-- Let `T ⊆ S` consist of lines on an irreducible real surface of degree
`d > 1`. Two distinct intersecting projective lines have at most `d` common
light neighbors in `T`, with an allowance of `k` more if the pair itself
meets lightly. All lightness tests use cutoff `k` on `S`. -/
public theorem incident_codegree [DecidableEq Line] [DecidableRel (LightMeet S k)]
    (ht : T ⊆ S) (hF : F.IsHomogeneous d) (hf : Irreducible F) (hd : 1 < d)
    (hs : ∀ L ∈ T, Contains F L) (hne : A ≠ B) (h : ¬Disjoint A.val B.val) :
    (neighbors T (LightMeet S k) A ∩ neighbors T (LightMeet S k) B).card ≤
      d + (if LightMeet S k A B then k else 0) := by
  classical
  let U := neighbors T (LightMeet S k) A ∩ neighbors T (LightMeet S k) B
  let I := U.filter fun L => L.val ≤ A.val ⊔ B.val
  obtain ⟨P, hp, hn, hl⟩ := plane_equation h
  have hi : I.card ≤ d := by
    rw [← mul_one d]
    refine common_lines_of_lt hF hf hp hn hd I ?_
    intro L hL
    obtain ⟨hu, he⟩ := Finset.mem_filter.mp hL
    exact ⟨hs L (mem_neighbors.mp (Finset.mem_inter.mp hu).1).1, hl L he⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (mt disjoint_iff.mpr h)
  have he (L) (hu : L ∈ U) (hi : L ∉ I) : LightMeet S k A B ∧ L ∈ starAt S x := by
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hu
    obtain ⟨ht', ha'⟩ := mem_neighbors.mp ha
    obtain ⟨y, hy, hyl, hy0⟩ := transversal_through
      (mt disjoint_comm.mp ha'.meet) (mt disjoint_comm.mp (mem_neighbors.mp hb).2.meet)
      (fun e => hi (Finset.mem_filter.mpr ⟨hu, e⟩))
    exact ⟨⟨hne, y, hy, hy0, ha'.small ⟨hy.1, hyl⟩ hy0⟩,
      mem_starAt.mpr ⟨ht ht', contains_intersection hne hy hy0 hyl hx⟩⟩
  split
  next hgood =>
    have hu : U ⊆ I ∪ starAt S x := fun L hL => Finset.mem_union.mpr
      (or_iff_not_imp_left.mpr fun hn => (he L hL hn).2)
    exact (Finset.card_le_card hu).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hi (hgood.small hx hx0)))
  next hbad =>
    exact (Finset.card_le_card (show U ⊆ I from fun L hL =>
      by_contra fun hn => hbad (he L hL hn).1)).trans (by simpa using hi)

end MathlibExt.Geometry.MotionIncidences
