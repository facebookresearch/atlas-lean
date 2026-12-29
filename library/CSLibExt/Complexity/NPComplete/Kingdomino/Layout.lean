/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Palette
import Mathlib.Order.SuccPred.Int

/-!
# Extending a partial layout

A clear strip of four columns suffices to activate a fresh contact, join the contacts for an
edge, and place a prize. Other signals may occupy disjoint strips at arbitrary heights.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino

open Selector Reduction

variable {A B C D : List PlacedCell} {u v : ℤ × ℤ} {x y : ℕ} {τ σ : List Domino}

/-- Two positions differing by one on one axis and agreeing on the other are adjacent on the
board. This is a corollary of Mathlib's `SimpleGraph.boxProd_adj`, `SimpleGraph.hasse_adj`
and `Order.covBy_iff_add_one_eq`. -/
theorem adj_of_step (h : (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.2 = v.2 ∨
    (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2) ∧ u.1 = v.1) : boardGraph.Adj u v := by
  simpa only [boardGraph, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
    Order.covBy_iff_add_one_eq] using h

/-- An occupied cell remains occupied when a board is extended. -/
theorem Occupied.mono (h : Occupied B x u) (s : B ⊆ C) : Occupied C x u := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, s ha⟩

/-- Extend a play by a second play from its end board. -/
theorem Plays.thenPlay (p : Plays A τ B) (q : Plays B σ C) : Plays A (τ ++ σ) C :=
  plays_append.mpr ⟨_, p, q⟩

/-- No color can be both present and absent. -/
theorem Absent.not_occupied (h : Absent B x) (u : ℤ × ℤ) : ¬Occupied B x u := by
  rintro ⟨_, hu⟩
  exact h _ hu rfl

/-- A position clear for a new placement. -/
def Free (B : List PlacedCell) (u : ℤ × ℤ) : Prop := u ≠ tower ∧ ∀ c ∈ B, c.1 ≠ u

/-- Appending a tile preserves every other free position. -/
theorem Free.extend {z} (h : Free B z) (hu : u ≠ z) (hv : v ≠ z) {a b} :
    Free (B ++ [(u, a), (v, b)]) z := by
  refine ⟨h.1, ?_⟩
  simp only [List.forall_mem_append, List.forall_mem_cons]
  exact ⟨h.2, hu, hv, by simp⟩

/-- If `u` and `v` are adjacent free sites on `B` and `u` is adjacent to a site occupied by
color `x`, then placing `tile x y` at `u` and `v` is a move from `B`. -/
theorem lay {z} (hz : Occupied B x z) (hu : Free B u) (hv : Free B v)
    (ha : boardGraph.Adj u v) (he : boardGraph.Adj u z) :
    Move B (tile x y) (B ++ [(u, x, x % 2), (v, y, y % 2)]) := by
  obtain ⟨a, hz⟩ := hz
  exact .put ⟨ha, hu.1, hv.1, fun c hc => ⟨hu.2 c hc, hv.2 c hc⟩,
    .inl (.inr ⟨_, hz, he, rfl⟩)⟩

/-- If `u` and `v` are adjacent free sites on `B` and `v` is adjacent to a site occupied by
color `y`, then placing `tile x y` at `u` and `v` is a move from `B`. -/
theorem layRight {z} (hz : Occupied B y z) (hu : Free B u) (hv : Free B v)
    (ha : boardGraph.Adj u v) (he : boardGraph.Adj v z) :
    Move B (tile x y) (B ++ [(u, x, x % 2), (v, y, y % 2)]) := by
  obtain ⟨a, hz⟩ := hz
  exact .put ⟨ha, hu.1, hv.1, fun c hc => ⟨hu.2 c hc, hv.2 c hc⟩,
    .inr (.inr ⟨_, hz, he, rfl⟩)⟩

/-- If `Joined` holds for each of two lists and every cell of every color shared by the lists
is uncrowned in both lists, then `Joined` holds for their concatenation. -/
theorem Joined.append (h : Joined B) (g : Joined C)
    (hc : ∀ x ∈ B, ∀ y ∈ C, x.2.1 = y.2.1 → x.2.2 = 0 ∧ y.2.2 = 0) : Joined (B ++ C) := by
  intro c he hn d hd e
  rcases List.mem_append.mp he with he | he <;> rcases List.mem_append.mp hd with hd | hd
  · exact (h c he hn d hd e).enlarge fun _ ho => ho.mono (fun _ ht => List.mem_append_left _ ht)
  · exact (hn (hc c he d hd e).1).elim
  · exact (hn (hc d hd c he e.symm).2).elim
  · exact (g c he hn d hd e).enlarge fun _ ho => ho.mono (fun _ ht => List.mem_append_right _ ht)

/-- If `Joined B` holds, the crown count of every cell of `B` is its color modulo two, and `x`
and `y` are even, then appending uncrowned cells of colors `x` and `y` at any positions
preserves `Joined`. -/
theorem Joined.even (h : Joined B) (ht : Tagged (B.map Prod.snd)) (hx : x % 2 = 0)
    (hy : y % 2 = 0) (u v : ℤ × ℤ) : Joined (B ++ [(u, x, x % 2), (v, y, y % 2)]) := by
  apply h.append
  · intro c hc hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (hn hx).elim
    · exact (hn hy).elim
  · intro c hc d hd e
    have t : c.2.2 = c.2.1 % 2 := ht _ (List.mem_map.mpr ⟨_, hc, rfl⟩)
    rw [t, e]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨hx, hx⟩
    · exact ⟨hy, hy⟩

/-- If the crown count of each cell of `B` equals its color modulo two, a move with `tile x y`
produces a board with the same parity rule. -/
theorem Move.tagged (m : Move B (tile x y) C) (ht : Tagged (B.map Prod.snd)) :
    Tagged (C.map Prod.snd) := by
  cases m with
  | lose => exact ht
  | put =>
    simp only [Tagged, List.map_append, List.map_cons, List.map_nil, List.forall_mem_append,
      List.forall_mem_cons, tile]
    exact ⟨ht, trivial, trivial, by simp⟩

/-- Each new cell lies in the indicated region of the board. -/
def Adds (B C : List PlacedCell) (P : ℤ × ℤ → Prop) : Prop :=
  ∀ c ∈ C, c ∈ B ∨ P c.1

/-- If `Adds B C P` holds and every site satisfying `P` satisfies `Q`, then `Adds B C Q` holds. -/
theorem Adds.mono {P Q} (h : Adds B C P) (f : ∀ u, P u → Q u) : Adds B C Q :=
  fun c hc => (h c hc).imp_right (f _)

/-- If `Adds A B P` and `Adds B C P` hold, then `Adds A C P` holds. -/
theorem Adds.trans {P} (h : Adds A B P) (g : Adds B C P) : Adds A C P := by
  intro c hc
  exact (g c hc).elim (h c) Or.inr

/-- A single placement lies in a region when its two endpoints do. -/
theorem adds_pair {P : ℤ × ℤ → Prop} {a b} (hu : P u) (hv : P v) :
    Adds B (B ++ [(u, a), (v, b)]) P := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact Or.inl h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact Or.inr (by assumption)

/-- There exists a height `b > 0` with color `x` at `(a, b)` on `B`. No cell in column `a`
is higher than `b`, and none in columns `a + 1` through `a + 3` is higher than `b + 2`. -/
def Ready (B : List PlacedCell) (x : ℕ) (a : ℤ) : Prop :=
  ∃ b : ℤ, 0 < b ∧ Occupied B x (a, b) ∧
    ∀ c ∈ B, (c.1.1 = a → c.1.2 ≤ b) ∧ (a < c.1.1 → c.1.1 ≤ a + 3 → c.1.2 ≤ b + 2)

/-- If `Ready B x a` and `B ⊆ C`, and every new cell of `C` lies outside columns `a` through
`a + 3` or at nonpositive height, then `Ready C x a` holds. -/
theorem Ready.keep {a} (h : Ready B x a) (sub : B ⊆ C)
    (ha : Adds B C (fun u => u.1 < a ∨ a + 3 < u.1 ∨ u.2 ≤ 0)) : Ready C x a := by
  obtain ⟨b, hb, ho, clear⟩ := h
  refine ⟨b, hb, ho.mono sub, fun c hc => ?_⟩
  rcases ha c hc with e | e
  · exact clear c e
  · omega

/-- Tagged board with all crowned colors connected. -/
def Fits (B : List PlacedCell) := Tagged (B.map Prod.snd) ∧ Joined B

/-- If `Fits B` holds and both `x` and `y` are even, then any move from `B` with `tile x y` ends
on a board satisfying `Fits`. -/
theorem Fits.silent (h : Fits B) (m : Move B (tile x y) C) (hx : x % 2 = 0)
    (hy : y % 2 = 0) : Fits C := by
  refine ⟨m.tagged h.1, ?_⟩
  cases m with
  | lose => exact h.2
  | put => exact h.2.even h.1 hx hy _ _

/-- If `Fits B` holds, `x` is odd and absent from `B`, and `y` is even, then any move from `B`
with `tile x y` ends on a board satisfying `Fits`. -/
theorem Fits.prize (h : Fits B) (m : Move B (tile x y) C) (ha : Absent B x)
    (hx : x % 2 = 1) (hy : y % 2 = 0) : Fits C := by
  refine ⟨m.tagged h.1, ?_⟩
  obtain ⟨u, v, _, rfl⟩ := m.required hx
  apply h.2.append
  · intro c hc hz d hd he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl
    · rcases hd with rfl | rfl
      · exact .refl
      · change x = y at he; omega
    · exact (hz hy).elim
  · intro c hc d hd he
    have ht : c.2.2 = c.2.1 % 2 := h.1 _ (List.mem_map.mpr ⟨_, hc, rfl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact (ha _ hc he).elim
    · rw [ht, he]; exact ⟨hy, hy⟩

/-- If color `x` is ready in column `a`, then for any `y` there is a move with `tile x y`
after which `y` is ready in column `a`. Every cell added by this move lies in that column
at a positive height. -/
theorem Ready.raise {a} (r : Ready B x a) (y : ℕ) :
    ∃ C, Move B (tile x y) C ∧ Ready C y a ∧ Adds B C (fun z => z.1 = a ∧ 0 < z.2) := by
  obtain ⟨b, hb, h, f⟩ := r
  have free (j : ℤ) (hj : b < j) : Free B (a, j) := by
    refine ⟨by simp only [tower, ne_eq, Prod.mk.injEq]; omega, ?_⟩
    intro c hc he
    have hle := (f c hc).1 (congrArg Prod.fst he)
    exact (not_lt_of_ge hle) (by rw [he]; exact hj)
  refine ⟨_, lay (y := y) h (free (b+1) (by omega)) (free (b+2) (by omega))
    (adj_of_step (by dsimp; omega)) (adj_of_step (by dsimp; omega)), ?_,
    adds_pair ⟨rfl, by dsimp; omega⟩ ⟨rfl, by dsimp; omega⟩⟩
  refine ⟨b + 2, by omega, ⟨_, List.mem_append_right _ (.tail _ (.head _))⟩, ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with old | new
  · have := f c old; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
    rcases new with rfl | rfl <;> dsimp <;> omega

end MetaMathlibExt.Complexity.NPComplete.Kingdomino
