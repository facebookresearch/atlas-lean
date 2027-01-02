/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Edges
import Mathlib.Data.Finset.Prod

/-!
# Long routes must meet each pitch of vertical wire

The ring rows need only a coarse upper bound: allow every horizontal step in three rows and
every vertical step in every fourth column. Even this overestimate leaves fewer unused edges
than one pitch. Count edges rather than tiles to allow a perpendicular final visit.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)} {q x y : ℕ} {w : List (ℕ × ℕ)}

/-- The vertical edge from row `y` to row `y+1` at column `x`. -/
def vert (y x : ℕ) : Sym2 (ℕ × ℕ) := s((y, x), (y + 1, x))

/-- The horizontal edge from column `x` to column `x+1` at row `y`. -/
def horiz (y x : ℕ) : Sym2 (ℕ × ℕ) := s((y, x), (y, x + 1))

private def below (n : ℕ) : Finset (Sym2 (ℕ × ℕ)) :=
  ((({0, 4, 16} : Finset ℕ) ×ˢ Finset.range (40 * n)).image fun e => horiz e.1 e.2) ∪
  ((Finset.range 16 ×ˢ Finset.range (10 * n)).image fun e => vert e.1 (4 * e.2))

private def rail (c : List (List ℕ)) (p : Port c) : Finset (Sym2 (ℕ × ℕ)) :=
  let l := Finset.range (altitude c p)
  let a := startCol c p
  let b := endCol c p
  let d := if address (c := c) p = (0, 0) then 0 else a - b + (b - a)
  (l.image fun j => vert (16 + j) a) ∪ (l.image fun j => vert (16 + j) b) ∪
    ((Finset.range d).image fun j => horiz (16 + altitude c p) (min a b + j))

private def cover (c : List (List ℕ)) : Finset (Sym2 (ℕ × ℕ)) :=
  below c.length ∪ Finset.univ.biUnion (rail c)

private theorem below_bound (n : ℕ) : (below n).card ≤ 280 * n := by
  unfold below
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
    Finset.card_image_le).trans ?_)
  have h : ({0, 4, 16} : Finset ℕ).card = 3 := rfl
  rw [Finset.card_product, Finset.card_product, h, Finset.card_range, Finset.card_range,
    Finset.card_range]
  omega

private theorem rail_bound (p : Port c) : (rail c p).card ≤ cost c.length (link c p) := by
  unfold rail
  dsimp only
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    Finset.card_image_le).trans ?_)
  simp only [Finset.card_range, cost, altitude, link, startCol, endCol, input, two_mul]
  exact le_rfl

private theorem cover_bound (c : List (List ℕ)) :
    (cover c).card ≤ 280 * c.length + ∑ p : Port c, cost c.length (link c p) := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (below_bound _)
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => rail_bound p)))

private theorem vertical_mem {p : Port c} (hx : Leg c p x) (hy : 16 ≤ y)
    (he : y < 16 + altitude c p) : vert y x ∈ cover c := by
  apply Finset.mem_union.mpr ∘ Or.inr
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union.mpr (Or.inl ?_)⟩
  apply Finset.mem_union.mpr
  rcases hx with rfl | rfl
  · exact Or.inl (Finset.mem_image.mpr ⟨y - 16, Finset.mem_range.mpr (by omega),
      by rw [show 16 + (y - 16) = y by omega]⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨y - 16, Finset.mem_range.mpr (by omega),
      by rw [show 16 + (y - 16) = y by omega]⟩)

private theorem vert_mem (a : IsFree (board q c) (y, x)) (b : IsFree (board q c) (y + 1, x)) :
    vert y x ∈ cover c := by
  by_cases h : 16 ≤ y
  · obtain ⟨p, hp, he⟩ := vertical_edge h a b
    exact vertical_mem hp h he
  have hx : x < 40 * c.length := ((free_iff _).mp a).2.1
  have h4 := low_vertical (by omega) a b
  refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
    ⟨(y, x / 4), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩))))
  change vert y (4 * (x / 4)) = vert y x
  congr 1
  omega

private theorem horiz_mem (a : IsFree (board q c) (y, x)) (b : IsFree (board q c) (y, x + 1)) :
    horiz y x ∈ cover c := by
  by_cases h : y ≤ 16
  · have hx := ((free_iff _).mp a).2.1
    have hr : y ∈ ({0, 4, 16} : Finset ℕ) := by simpa using low_horizontal h a b
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨(y, x), Finset.mem_product.mpr ⟨hr, Finset.mem_range.mpr hx⟩, rfl⟩))))
  obtain ⟨p, rfl, ⟨hn, ha⟩, _, hb⟩ := horizontal_edge (by omega) a b
  apply Finset.mem_union.mpr ∘ Or.inr
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union.mpr (Or.inr ?_)⟩
  refine Finset.mem_image.mpr ⟨x - min (startCol c p) (endCol c p), ?_, ?_⟩
  · rw [Finset.mem_range, ite_eq_right hn]
    omega
  · congr 1
    omega

private theorem cover_adj {u v : ℕ × ℕ} (a : IsFree (board q c) u) (b : IsFree (board q c) v)
    (e : Adjacent u v) : s(u, v) ∈ cover c := by
  obtain ⟨i, x⟩ := u
  obtain ⟨j, z⟩ := v
  obtain ⟨d, _, hd⟩ := e
  simp only [Toward] at hd
  rcases hd with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · rw [Sym2.eq_swap]; exact vert_mem b a
  · exact horiz_mem a b
  · exact vert_mem a b
  · rw [Sym2.eq_swap]; exact horiz_mem b a

private theorem route_subset (hn : 0 < c.length) (h : Route (board q c) w) :
    usedEdges (board q c) w ⊆ cover c := by
  rw [usedEdges, h.1]
  apply Finset.image_subset_iff.mpr
  intro k hk
  rw [Finset.mem_range] at hk
  refine cover_adj ?_ (h.free_of_pos (by omega) hk).1 (h.2.2.2.1 k hk)
  by_cases e : k = 0
  · subst k
    exact (wellFormed_board hn).2.2.2.1
  · exact (h.free_of_pos (by omega) hk.le).1

/-- If there are at least `q` triples, a route must meet every pitch-long interval of edges
on a single vertical leg. -/
theorem meets_pitch {p : Port c} (hq : q ≤ c.length) (h : Route (board q c) w)
    (hx : Leg c p x) (hy : 16 ≤ y) (hi : y + pitch c.length ≤ 16 + altitude c p) :
    ∃ j < pitch c.length, vert (y + j) x ∈ usedEdges (board q c) w := by
  have hn : 0 < c.length := Nat.zero_lt_of_lt p.1.isLt
  by_contra! hm
  have inj : Function.Injective (fun j => vert (y + j) x) := by
    intro j k e
    simp only [vert, Sym2.eq_iff, Prod.mk.injEq] at e
    omega
  have sub : (Finset.range (pitch c.length)).image (fun j => vert (y + j) x) ⊆
      cover c \ usedEdges (board q c) w := by
    apply Finset.image_subset_iff.mpr
    intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_sdiff.mpr ⟨vertical_mem hx (by omega) (by omega), hm j hj⟩
  have hle := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_range,
    Finset.card_sdiff_of_subset (route_subset hn h), h.card_usedEdges, target_board, pitch] at hle
  have := cover_bound c
  omega

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
