/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Propagation
import Mathlib.Tactic.FinCases

/-!
# Geometry of a saturated selector

The middle cell of the upper hub serves as the common origin of three walks. The other
upper cells, the three bridges and the common lower hub provide the arms. The resulting
obstruction also traps a signal starting from the corresponding bridge.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

open Selector

private abbrev Pt := ℤ × ℤ

/-- A set of at most twenty sites covering both hubs and all three bridges of selector `i`
on board `B`, together with their contacts. The upper hub consists of three distinct crowned
sites, each adjacent to a crowned cell of its bridge. Each bridge also has a cell adjacent
to a crowned lower hub cell. -/
structure Skeleton (B : List PlacedCell) (i : ℕ) where
  /-- A covering set, possibly including sites outside the hubs and bridges. -/
  sites : Finset (ℤ × ℤ)
  /-- The covering set has at most twenty sites. -/
  bound : sites.card ≤ 20
  /-- Coverage of both hubs and all three bridges. -/
  contains : ∀ u, Occupied B (lower i) u ∨ Occupied B (upper i) u ∨
    (∃ k : Fin 3, Occupied B (bar i k) u) → u ∈ sites
  /-- The three upper contacts indexed by port. -/
  top : Fin 3 → ℤ × ℤ
  /-- The three contacts use distinct cells. -/
  inj : Function.Injective top
  /-- These contacts exhaust the upper hub. -/
  cover : ∀ u, Occupied B (upper i) u → ∃ k, u = top k
  /-- Each contact is a crowned upper cell. -/
  top_mem : ∀ k, (top k, upper i, 1) ∈ B
  /-- The bridge endpoint of each contact. -/
  head : Fin 3 → ℤ × ℤ
  /-- Each endpoint is a crowned bridge cell. -/
  head_mem : ∀ k, (head k, bar i k, 1) ∈ B
  /-- The two cells share a side. -/
  ax : ∀ k, boardGraph.Adj (top k) (head k)
  /-- Each bridge also touches the lower hub. -/
  foot : ∀ k : Fin 3, ∃ x y, (x, lower i, 1) ∈ B ∧ Occupied B (bar i k) y ∧ boardGraph.Adj y x

variable {B : List PlacedCell} {i : ℕ} (s : Skeleton B i)

private theorem middle (hj : Joined B) :
    ∃ m, ∀ k, k ≠ m → boardGraph.Adj (s.top m) (s.top k) := by
  have near (k l : Fin 3) (h : k ≠ l) : ∃ j, j ≠ k ∧ boardGraph.Adj (s.top k) (s.top j) := by
    have p := hj.route (s.top_mem k) (show Occupied B (upper i) (s.top l) from ⟨1, s.top_mem l⟩)
    rcases Relation.ReflTransGen.cases_head p with e | ⟨u, ⟨_, hu, ha⟩, _⟩
    · exact (h (s.inj e)).elim
    obtain ⟨j, rfl⟩ := s.cover _ hu
    exact ⟨j, by rintro rfl; exact ha.ne rfl, ha⟩
  have alt (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      boardGraph.Adj (s.top x) (s.top y) ∨ boardGraph.Adj (s.top x) (s.top z) := by
    obtain ⟨j, hj, ha⟩ := near x y hxy
    rcases (show j = y ∨ j = z by omega) with rfl | rfl <;> tauto
  have center (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (a : boardGraph.Adj (s.top x) (s.top y)) (b : boardGraph.Adj (s.top x) (s.top z)) :
      ∀ k, k ≠ x → boardGraph.Adj (s.top x) (s.top k) := by
    intro k hk
    rcases (show k = y ∨ k = z by omega) with rfl | rfl <;> assumption
  have h₀ := alt 0 1 2 (by decide) (by decide) (by decide)
  have h₁ := alt 1 0 2 (by decide) (by decide) (by decide)
  have h₂ := alt 2 0 1 (by decide) (by decide) (by decide)
  by_cases a : boardGraph.Adj (s.top 0) (s.top 1)
  · rcases h₂ with h | h
    · exact ⟨0, center 0 1 2 (by decide) (by decide) (by decide) a h.symm⟩
    · exact ⟨1, center 1 0 2 (by decide) (by decide) (by decide) a.symm h.symm⟩
  · exact ⟨2, center 2 0 1 (by decide) (by decide) (by decide) (h₀.resolve_left a).symm
      (h₁.resolve_left (fun h => a h.symm)).symm⟩

private def arm (m k : Fin 3) (u : Pt) : Prop :=
  (k ≠ m ∧ u = s.top k) ∨ Occupied B (bar i k) u ∨ Occupied B (lower i) u

private def first (m k : Fin 3) := if k = m then s.head k else s.top k

private theorem along (m k : Fin 3) {P : Pt → Prop} (u : Pt)
    (hp : k ≠ m → P (s.top k)) (hbar : ∀ w, Occupied B (bar i k) w → P w)
    (h : Joined B) (hu : Occupied B (bar i k) u) : Route P (first s m k) u := by
  have r := (h.route (s.head_mem k) hu).enlarge hbar
  unfold first
  split
  · exact r
  · rename_i e
    exact Relation.ReflTransGen.head ⟨hp e, hbar _ ⟨1, s.head_mem k⟩, s.ax k⟩ r

/-- **Trapping a seed.** Given a selector skeleton on a board with distinct positions and
`Joined B`, there exist a bridge `k`, a set of sites `P` and a site `z` such that every cell
of bridge `k` lies in `P` and is reachable from `z` within `P`. All signal cells of this port
at stages 0 through 401 lie in `P`, and every route from `z` within `P` ends in the coordinate
box of the skeleton's covering set. -/
theorem Skeleton.pocket (hn : (B.map Prod.fst).Nodup) (hj : Joined B) :
    ∃ (k : Fin 3) (P : ℤ × ℤ → Prop) (z : ℤ × ℤ),
      (∀ u, Occupied B (bar i k) u → Route P z u ∧ P u) ∧
      (∀ j ≤ 401, ∀ u, Occupied B (wire i k j) u → P u) ∧
      (∀ u, Route P z u → u ∈ box s.sites) := by
  obtain ⟨m, hm⟩ := middle s hj
  have tops (k) : Occupied B (upper i) (s.top k) := ⟨1, s.top_mem k⟩
  have heads (k : Fin 3) : Occupied B (bar i k) (s.head k) := ⟨1, s.head_mem k⟩
  have diff {x y u} (hx : Occupied B x u) (hy : Occupied B y u) : x = y := hx.unique hy hn
  have no (k : Fin 3) (u : Pt) {x : ℕ} (hx : Occupied B x u) (hb : x ≠ upper i)
      (hl : x ≠ lower i) (hv : x ≠ bar i k) : u ≠ s.top m ∧ ¬arm s m k u := by
    refine ⟨fun e => hb (diff hx (e.symm ▸ tops m)), ?_⟩
    rintro (⟨_, rfl⟩ | h | h)
    · exact hb (diff hx (tops k))
    · exact hv (diff hx h)
    · exact hl (diff hx h)
  have nt (k l : Fin 3) (e : k ≠ l) : ¬arm s m l (s.top k) := by
    rintro (⟨_, eq⟩ | h | h)
    · exact e (s.inj eq)
    · have := diff (tops k) h; unfold upper bar at this; omega
    · have := diff (tops k) h; unfold upper lower at this; omega
  have free (k : Fin 3) : ¬arm s m k (s.top m) := by
    by_cases e : m = k
    · subst k
      rintro (⟨h, _⟩ | h | h)
      · exact h rfl
      · have := diff (tops m) h; unfold upper bar at this; omega
      · have := diff (tops m) h; unfold upper lower at this; omega
    · exact nt m k e
  have apart (k l : Fin 3) (e : k ≠ l) : ¬arm s m l (first s m k) := by
    unfold first
    split
    · exact (no l _ (heads k) (by unfold bar upper; omega) (by unfold bar lower; omega)
        (by unfold bar; omega)).2
    · exact nt k l e
  have member (k) : arm s m k (first s m k) := by
    unfold first
    split
    · exact .inr (.inl (heads k))
    · rename_i e; exact .inl ⟨e, rfl⟩
  have inj : Function.Injective (first s m) := by
    intro k l e
    by_contra ne
    exact apart k l ne (e.symm ▸ member l)
  have ha (k) : boardGraph.Adj (s.top m) (first s m k) := by
    unfold first
    split
    · rename_i e; subst k; exact s.ax m
    · exact hm _ (by assumption)
  obtain ⟨a, _, ha', _⟩ := s.foot 0
  have walk (k) : Route (arm s m k) (first s m k) a := by
    obtain ⟨x, y, hx, hy, he⟩ := s.foot k
    have r := along s m k y (P := arm s m k) (fun e => .inl ⟨e, rfl⟩)
      (fun _ h => .inr (.inl h)) hj hy
    have t := (hj.route hx (show Occupied B (lower i) a from ⟨1, ha'⟩)).enlarge
      (Q := arm s m k) (fun _ h => .inr (.inr h))
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail r
      ⟨.inr (.inl hy), .inr (.inr ⟨1, hx⟩), he⟩) t
  have inside (k u) (h : arm s m k u) : u ∈ s.sites := by
    apply s.contains
    rcases h with ⟨_, rfl⟩ | h | h
    · exact .inr (.inl (tops k))
    · exact .inr (.inr ⟨k, h⟩)
    · exact .inl h
  obtain ⟨k, trap⟩ := trapped (s.contains _ (.inr (.inl (tops m)))) inside free member inj ha
    walk apart
  let P (u : Pt) := u ≠ s.top m ∧ ∀ l, k ≠ l → ¬arm s m l u
  have barFree (u) (h : Occupied B (bar i k) u) : P u := by
    refine ⟨?_, fun l ne => (no l _ h (by unfold bar upper; omega)
      (by unfold bar lower; omega) (by unfold bar; omega)).2⟩
    intro e; subst u
    have := diff h (tops m); unfold bar upper at this; omega
  refine ⟨k, P, first s m k, fun u hu => ⟨along s m k u ?_ barFree hj hu, barFree u hu⟩,
    ?_, trap⟩
  · exact fun e => ⟨s.inj.ne e, nt k⟩
  · intro j hj' u hu
    have aux (l) := no l _ hu (by unfold wire upper; omega) (by unfold wire lower; omega)
      (by unfold wire bar; omega)
    exact ⟨(aux k).1, fun l _ => (aux l).2⟩

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
