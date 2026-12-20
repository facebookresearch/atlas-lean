/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Lattice.Bounded

/-! # Short's first-player strategy in Shannon's switching game -/

@[expose] public section

namespace MathlibExt.GameTheory.ShannonSwitching

open Finset

variable {E V : Type*}

/-- **Connection using specified edges.** Vertices $u,v$ are joined if an undirected walk
from $u$ to $v$ uses only the specified edge identifiers. A vertex is joined to itself.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.12 and Figure 1.17, p. 27, describe
connection of the two terminals by reinforced edges. The edge-identifier walk relation,
including its reflexive case at an arbitrary vertex, is defined here. -/
inductive Joined (ends : E → V × V) (edges : Set E) : V → V → Prop where
  | refl (v : V) : Joined ends edges v v
  | edge {e : E} (mem : e ∈ edges) : Joined ends edges (ends e).1 (ends e).2
  | symm {v w} (path : Joined ends edges v w) : Joined ends edges w v
  | trans {u v w} (left : Joined ends edges u v) (right : Joined ends edges v w) :
      Joined ends edges u w

private theorem Joined.lift {d : E → V × V} {X Y : Set E} {u v}
    (h : Joined d X u v) (each : ∀ e ∈ X, Joined d Y (d e).1 (d e).2) : Joined d Y u v := by
  induction h with
  | refl => exact .refl _
  | edge he => exact each _ he
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

private theorem Joined.mono {d : E → V × V} {X Y : Set E} {u v} (h : Joined d X u v)
    (inc : X ⊆ Y) : Joined d Y u v := h.lift fun _ he => .edge (inc he)

private theorem Joined.preserves {d : E → V × V} {X : Set E} {u v} (h : Joined d X u v)
    (P : V → Prop) (he : ∀ e ∈ X, P (d e).1 ↔ P (d e).2) : P u ↔ P v := by
  induction h with
  | refl => rfl
  | edge h => exact he _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

private abbrev Spans (d : E → V × V) (X : Set E) := ∀ u v, Joined d X u v

/-- **Winning after a reinforcement.** Short has already won if the reinforced edges $S$ join
the terminals. Otherwise Cut moves on the nonempty free set $F$; for every deletion Short must
be able to reinforce a different free edge and force a win on the smaller board. Each move
permanently removes the chosen edge from the free set. The inductive condition describes a
finite winning strategy against every legal choice of Cut.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December
13, 2016, Example 1.2.12, for the game; the recursive formulation of a winning strategy is this
definition's. -/
def ShortWin [DecidableEq E] (d : E → V × V) (A B : V) (S F : Finset E) : Prop :=
  Joined d (S : Set E) A B ∨ (F.Nonempty ∧ ∀ e, (he : e ∈ F) → ∃ f ∈ F.erase e,
    ShortWin d A B (insert f S) ((F.erase e).erase f))
termination_by F.card
decreasing_by exact card_erase_le.trans_lt (card_erase_lt_of_mem he)

-- Removing an essential edge of a connected set leaves two components. A second connected
-- set must have an edge crossing between them; adding it substitutes for the deleted edge.
private theorem replacement {d : E → V × V} {X Y : Set E} (hx : Spans d X) (hy : Spans d Y)
    (e : E) (lost : ¬ Spans d (X \ {e})) :
    ∃ f ∈ Y, f ∉ X \ {e} ∧ Spans d (insert f (X \ {e})) := by
  classical
  let T := X \ {e}
  let a := (d e).1
  let b := (d e).2
  have restore {Z : Set E} (inc : T ⊆ Z) (bridge : Joined d Z a b) : Spans d Z := by
    intro u v
    apply (hx u v).lift
    intro g hg
    by_cases eq : g = e
    · subst g; exact bridge
    · exact .edge (inc ⟨hg, eq⟩)
  have hab : ¬ Joined d T a b := fun h => lost (restore (fun _ h => h) h)
  let P := Joined d T a
  let Q := Joined d T b
  have both (v : V) : P v ∨ Q v := by
    apply ((hx a v).preserves (fun w => P w ∨ Q w) ?_).mp (Or.inl (.refl _))
    intro g hg
    by_cases eq : g = e
    · subst g; exact iff_of_true (Or.inl (.refl _)) (Or.inr (.refl _))
    · have t : Joined d T (d g).1 (d g).2 := .edge ⟨hg, eq⟩
      constructor <;> rintro (h | h)
      · exact Or.inl (h.trans t)
      · exact Or.inr (h.trans t)
      · exact Or.inl (h.trans t.symm)
      · exact Or.inr (h.trans t.symm)
  obtain ⟨f, hf, cross⟩ : ∃ f ∈ Y, ¬ (P (d f).1 ↔ P (d f).2) := by
    by_contra! h
    exact hab (((hy a b).preserves P h).mp (.refl _))
  have nmem : f ∉ T := by
    intro ht; have t : Joined d T (d f).1 (d f).2 := .edge ht
    exact cross ⟨fun h => h.trans t, fun h => h.trans t.symm⟩
  refine ⟨f, hf, nmem, restore (Set.subset_insert _ _) ?_⟩
  have link : Joined d (insert f T) (d f).1 (d f).2 := .edge (Set.mem_insert _ _)
  by_cases hl : P (d f).1
  · have nr : ¬ P (d f).2 := fun hr => cross (iff_of_true hl hr)
    have hr := (both (d f).2).resolve_left nr
    exact ((hl.mono (Set.subset_insert _ _)).trans link).trans
      (hr.mono (Set.subset_insert _ _)).symm
  · have hr : P (d f).2 := by by_contra hn; exact cross (iff_of_false hl hn)
    have l := (both (d f).1).resolve_left hl
    exact ((hr.mono (Set.subset_insert _ _)).trans link.symm).trans
      (l.mono (Set.subset_insert _ _)).symm

private structure Certificate (d : E → V × V) (S F : Finset E) : Prop where
  witness : ∃ X Y : Set E, Spans d X ∧ Spans d Y ∧ (↑S : Set E) ⊆ X ∧
    (↑S : Set E) ⊆ Y ∧ X ⊆ ↑S ∪ ↑F ∧ Y ⊆ ↑S ∪ ↑F ∧ X ∩ Y ⊆ ↑S

private theorem response [DecidableEq E] {d : E → V × V} {S F : Finset E} {X Y : Set E}
    (hx : Spans d X) (hy : Spans d Y) (sx : (↑S : Set E) ⊆ X) (sy : (↑S : Set E) ⊆ Y)
    (ix : X ⊆ ↑S ∪ ↑F) (iy : Y ⊆ ↑S ∪ ↑F) (inter : X ∩ Y ⊆ ↑S)
    {A B : V} (notWon : ¬ Joined d (↑S : Set E) A B) (e : E) (eY : e ∉ Y) :
    ∃ f ∈ F.erase e, Certificate d (insert f S) ((F.erase e).erase f) := by
  classical
  obtain ⟨f, hf, fresh, span⟩ : ∃ f ∈ Y, f ∉ S ∧ Spans d (insert f (X \ {e})) := by
    by_cases ok : Spans d (X \ {e})
    · obtain ⟨f, hf, hs⟩ : ∃ f ∈ Y, f ∉ S := by
        by_contra! h; exact notWon ((hy A B).mono h)
      exact ⟨f, hf, hs, fun u v => (ok u v).mono (Set.subset_insert _ _)⟩
    · obtain ⟨f, hf, hn, span⟩ := replacement hx hy e ok
      exact ⟨f, hf, fun hs => hn ⟨sx hs, fun eq => eY (eq ▸ hf)⟩, span⟩
  have fe : f ≠ e := fun eq => eY (eq ▸ hf)
  refine ⟨f, mem_erase.mpr ⟨fe, (iy hf).resolve_left fresh⟩, ⟨⟨insert f (X \ {e}), Y,
    span, hy, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro g hg; rcases mem_insert.mp hg with rfl | hs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨sx hs, fun eq => eY (eq ▸ sy hs)⟩
  · intro g hg; rcases mem_insert.mp hg with rfl | hs
    · exact hf
    · exact sy hs
  · intro g hg; rcases Set.mem_insert_iff.mp hg with rfl | ⟨hX, hne⟩
    · exact Or.inl (mem_insert_self _ _)
    · rcases ix hX with hs | hF
      · exact Or.inl (mem_insert_of_mem hs)
      · by_cases eq : g = f
        · subst g; exact Or.inl (mem_insert_self _ _)
        · exact Or.inr (mem_erase.mpr ⟨eq, mem_erase.mpr ⟨hne, hF⟩⟩)
  · intro g hg; rcases iy hg with hs | hF
    · exact Or.inl (mem_insert_of_mem hs)
    · by_cases eq : g = f
      · subst g; exact Or.inl (mem_insert_self _ _)
      · exact Or.inr (mem_erase.mpr ⟨eq, mem_erase.mpr ⟨fun h => eY (h ▸ hg), hF⟩⟩)
  · rintro g ⟨hg, hY⟩; rcases Set.mem_insert_iff.mp hg with rfl | hX
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (inter ⟨hX.1, hY⟩)

private theorem certified [DecidableEq E] {d : E → V × V} (A B : V) (S F : Finset E)
    (sep : Disjoint S F) (cert : Certificate d S F) : ShortWin d A B S F := by
  classical
  rw [ShortWin]
  by_cases won : Joined d (↑S : Set E) A B
  · exact Or.inl won
  obtain ⟨X, Y, hx, hy, sx, sy, ix, iy, inter⟩ := cert.witness
  refine Or.inr ⟨?_, ?_⟩
  · by_contra! h; rw [h] at ix; exact won ((hx A B).mono (by simpa using ix))
  intro e he
  have resp : ∃ f ∈ F.erase e, Certificate d (insert f S) ((F.erase e).erase f) := by
    by_cases eY : e ∈ Y
    · have eX : e ∉ X := fun h => disjoint_left.mp sep (inter ⟨h, eY⟩) he
      exact response hy hx sy sx iy ix (by rwa [Set.inter_comm]) won e eX
    · exact response hx hy sx sy ix iy inter won e eY
  obtain ⟨f, hf, cert'⟩ := resp
  refine ⟨f, hf, certified A B _ _ ?_ cert'⟩
  rw [disjoint_left]; intro g hg hF; rcases mem_insert.mp hg with rfl | hs
  · exact (mem_erase.mp hF).1 rfl
  · exact disjoint_left.mp sep hs (mem_erase.mp (mem_erase.mp hF).2).2
termination_by F.card
decreasing_by exact card_erase_le.trans_lt (card_erase_lt_of_mem he)

/-- **Wired grid vertices.** For $L=n+1$ columns there are two terminal vertices and $n$
interior rows of $L$ vertices each. Each end row represents one terminal.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.12 and Figure 1.17, pp. 27–28, describe the
grid with both end rows wired. The two terminal constructors and the indexing of interior
vertices by $n$ are defined here. -/
inductive Vertex (n : ℕ) where
  | bottom | top | mid (x : Fin (n + 1)) (y : Fin n)
  deriving DecidableEq

/-- **Switching-board edge identifiers.** The board has $(n+1)^2$ vertical edges and $n^2$
horizontal edges in the interior rows. Identifiers distinguish edges even if wiring identifies
their endpoints.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.12 and Figure 1.17, pp. 27–28, give the
wired grid. The two indexed families of individual edges, their sizes and the handling of
coincident endpoints are defined here. -/
abbrev Edge (n : ℕ) := (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)

/-- **Vertex at a row and column.** In column $x$, row zero is the bottom terminal. Rows
$1,\ldots,n$ index interior vertices; a row index of $n+1$ or larger maps to the top terminal.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.12 and Figure 1.17, pp. 27–28, identify
vertices in each end row of the grid. The row-number map and its extension to arguments
above the top row are conventions defined here. -/
def node {n : ℕ} (x : Fin (n + 1)) (y : ℕ) : Vertex n :=
  if y = 0 then .bottom else if h : y - 1 < n then .mid x ⟨y - 1, h⟩ else .top

private theorem node_bot {n} (x : Fin (n + 1)) : node x 0 = .bottom := by simp [node]
private theorem node_top {n} (x : Fin (n + 1)) : node x (n + 1) = .top := by simp [node]
private theorem node_mid {n} (x : Fin (n + 1)) (y : Fin n) : node x (y.val + 1) = .mid x y := by
  simp [node, y.isLt]

/-- **Wired switching board.** With $L=n+1$, the board has $L$ columns and $L+1$ rows of vertices.
Each vertical edge has its own identifier and each horizontal edge in an interior row joins two
neighbouring columns. Identifying all vertices in each end row gives the two terminals.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.12 and Figure 1.17, pp. 27–28, describe the
rectangular board and identify each end row. The endpoint map for the distinct vertical and
horizontal edge identifiers is defined here. -/
def endpoints (n : ℕ) : Edge n → Vertex n × Vertex n
  | .inl (x, k) => (node x k.val, node x (k.val + 1))
  | .inr (j, k) => (node j.castSucc (k.val + 1), node j.succ (k.val + 1))

private def blue (n : ℕ) : Set (Edge n) := {e | match e with
  | .inl (x, k) => x = 0 ∨ k ≠ x | .inr _ => False}
private def red (n : ℕ) : Set (Edge n) := {e | match e with
  | .inl (x, k) => k = x | .inr _ => True}

private theorem vertical {n} (X : Set (Edge n)) (x : Fin (n + 1)) (l h : ℕ) (lh : l ≤ h)
    (hh : h ≤ n + 1) (inc : ∀ k : Fin (n + 1), l ≤ k.val → k.val < h → Sum.inl (x, k) ∈ X) :
    Joined (endpoints n) X (node x l) (node x h) := by
  induction h with
  | zero =>
    have hl : l = 0 := by omega
    subst l; exact .refl _
  | succ h ih =>
    by_cases eq : l = h + 1
    · subst l; exact .refl _
    let k : Fin (n + 1) := ⟨h, by omega⟩
    exact (ih (by omega) (by omega) (fun j lo hi => inc j lo (by omega))).trans
      (.edge (e := Sum.inl (x, k)) (inc k (by change l ≤ h; omega) (by change h < h + 1; omega)))

private theorem span_blue (n : ℕ) : Spans (endpoints n) (blue n) := by
  have whole := vertical (blue n) 0 0 (n + 1) (by omega) le_rfl fun _ _ _ => Or.inl rfl
  rw [node_bot, node_top] at whole
  have reach (v : Vertex n) : Joined (endpoints n) (blue n) .bottom v := by
    cases v with
    | bottom => exact .refl _
    | top => exact whole
    | mid x y =>
      by_cases low : y.val + 1 ≤ x.val
      · have p := vertical (blue n) x 0 (y.val + 1) (by omega) (by omega) fun k _ hk =>
          Or.inr (show k ≠ x from fun e => by subst k; omega)
        simpa only [node_bot, node_mid] using p
      · have p := vertical (blue n) x (y.val + 1) (n + 1) (by omega) le_rfl fun k hk _ =>
          Or.inr (show k ≠ x from fun e => by subst k; omega)
        rw [node_mid, node_top] at p; exact whole.trans p.symm
  exact fun u v => (reach u).symm.trans (reach v)

private theorem span_red (n : ℕ) : Spans (endpoints n) (red n) := by
  have row (y : ℕ) (hy : y ≤ n + 1) (x : Fin (n + 1)) :
      Joined (endpoints n) (red n) (node 0 y) (node x y) := by
    by_cases bot : y = 0
    · subst y; simp only [node_bot]; exact .refl _
    by_cases top : y = n + 1
    · subst y; simp only [node_top]; exact .refl _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero bot
    let ky : Fin n := ⟨k, by omega⟩
    induction x using Fin.induction with
    | zero => exact .refl _
    | succ j ih => exact ih.trans (.edge (e := Sum.inr (j, ky)) trivial)
  have reach (h : ℕ) (hh : h ≤ n + 1) (x : Fin (n + 1)) :
      Joined (endpoints n) (red n) .bottom (node x h) := by
    induction h generalizing x with
    | zero => rw [node_bot]; exact .refl _
    | succ k ih =>
      let j : Fin (n + 1) := ⟨k, by omega⟩
      have vert : Joined (endpoints n) (red n) (node j k) (node j (k + 1)) :=
        .edge (e := Sum.inl (j, j)) rfl
      exact (((ih (by omega) j).trans vert).trans (row _ hh j).symm).trans (row _ hh x)
  have root (v : Vertex n) : Joined (endpoints n) (red n) .bottom v := by
    cases v with
    | bottom => exact .refl _
    | top => simpa only [node_top] using reach (n + 1) le_rfl 0
    | mid x y => simpa only [node_mid] using reach (y.val + 1) (by omega) x
  exact fun u v => (root u).symm.trans (root v)

/-- **Short wins moving first on the wired rectangular grid.** For every positive $L=n+1$,
on the $L\times(L+1)$ board with bottom and top rows identified to their respective terminals,
Short can reinforce an opening edge and thereafter force a reinforced path between the terminals
against every legal deletion by Cut. Edges, once taken, cannot be reused.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 1.2.14, p. 29, states Short's first-player win
on the wired rectangular board of Example 1.2.12. The indexed strategy assertion over all
legal deletions, including its one-column boundary case, is proved here. -/
theorem short_wins_first (n : ℕ) : ∃ e : Edge n,
    ShortWin (endpoints n) .bottom .top {e} (univ.erase e) := by
  let e : Edge n := Sum.inl (0, 0)
  refine ⟨e, certified _ _ _ _ (by simp)
    ⟨⟨blue n, red n, span_blue n, span_red n, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro f hf; have eq := mem_singleton.mp hf; subst f; exact Or.inl rfl
  · intro f hf; have eq := mem_singleton.mp hf; subst f; rfl
  · intro f _; by_cases h : f = e <;> simp [h]
  · intro f _; by_cases h : f = e <;> simp [h]
  · rintro (⟨x, k⟩ | ⟨j, k⟩) ⟨b, r⟩
    · change x = 0 ∨ k ≠ x at b; change k = x at r
      rcases b with h | h
      · subst x; subst k; exact mem_singleton_self _
      · exact (h r).elim
    · exact False.elim b

end MathlibExt.GameTheory.ShannonSwitching
