/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! # The triangular connection game Y

Coordinates $(x,y)$ with $x+y\le n$ index the hexagons on a board of side $n+1$.
The smaller board indexes upward-pointing triples of mutually adjacent cells on the larger one.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.3, Example 1.2.7 and Theorem 1.2.8, pp. 24–26,
define Y and prove its filled-board alternative by reduction. The coordinate representation
of the triangle and the smaller-board indexing are used here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.GameOfY

/-- **Cell coordinates for Y.** A hexagon is indexed by two natural coordinates $(x,y)$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.7, p. 24, describes cells of a triangular
Hex board. Pairs of natural numbers are the coordinate convention defined here, not
coordinates specified in the example. -/
abbrev Cell := ℕ × ℕ

/-- **Triangular Y board.** The cells on a board of side length $n+1$ are the natural
coordinate pairs $(x,y)$ satisfying $x+y\le n$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.7, p. 24, gives the triangular board. The
side parameter $n+1$ and coordinate inequality for membership are defined here. -/
def Inside (n : ℕ) (p : Cell) : Prop := p.1 + p.2 ≤ n

/-- **Closed hexagonal adjacency.** Cells $p,q$ coincide or are hexagonal neighbours when
the differences of their two coordinates and of their coordinate sums are each at most one in
absolute value.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.7, p. 24, uses connected regions of
hexagonal cells. The closed relation, including equality, and its three coordinate-distance
tests are defined here. -/
def Near (p q : Cell) : Prop :=
  p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1 ∧
  p.1 + p.2 ≤ q.1 + q.2 + 1 ∧ q.1 + q.2 ≤ p.1 + p.2 + 1

private theorem near_symm {p q : Cell} (h : Near p q) : Near q p := by unfold Near at *; omega

/-- **Sides of the Y board.** For side index $s=0,1,2$, respectively, the supporting lines
are $x=0$, $y=0$, and $x+y=n$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.7, p. 24, uses the three sides of the board.
Their numerical indices and supporting coordinate equations are defined here. -/
def Side (n : ℕ) (s : Fin 3) (p : Cell) : Prop :=
  if s = 0 then p.1 = 0 else if s = 1 then p.2 = 0 else p.1 + p.2 = n

/-- **Cells of a specified colour.** These are the cells inside the triangle of side $n+1$
whose colour under $c$ is $b$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.7, p. 24, uses monochromatic connected
regions. The restricted type of cells satisfying the coordinate bound and color test is
defined here. -/
abbrev Good (n : ℕ) (c : Cell → Bool) (b : Bool) := {p : Cell // Inside n p ∧ c p = b}

/-- **Monochromatic connection.** Two cells of colour $b$ on the board are connected if a
finite sequence of neighbouring or equal cells of that colour joins them. The length may be zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Example 1.2.7 and the proof of Theorem 1.2.8, pp. 24–26,
use chains of same-colored hexagons. The inductive path representation with repeated cells
and a zero-length path is defined here. -/
inductive Path {n : ℕ} {c : Cell → Bool} {b : Bool} (u : Good n c b) : Good n c b → Prop where
  | refl : Path u u
  | step {v : Good n c b} (path : Path u v) (w : Good n c b) (edge : Near v.val w.val) : Path u w

private theorem Path.trans {n c b} {u v w : Good n c b} (p : Path u v) (q : Path v w) :
    Path u w := by
  induction q with
  | refl => exact p
  | step _ w e ih => exact ih.step w e

private theorem Path.symm {n c b} {u v : Good n c b} (p : Path u v) : Path v u := by
  induction p with
  | refl => exact .refl
  | step _ w e ih => exact ((Path.refl.step _ (near_symm e))).trans ih

/-- **A winning Y.** A colour connects all three sides if one cell of that colour can be joined
to a cell on each side by a path consisting only of cells of the same colour. Endpoints on two
sides can coincide at a corner. Coordinates index a triangular array of $n+1$ cells per side.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December
13, 2016, Example 1.2.7, which describes a Y as a monochromatic connected region meeting all
three sides; the formulation through one cell joined to each side is this definition's. -/
def HasY (n : ℕ) (c : Cell → Bool) (b : Bool) : Prop :=
  ∃ u : Good n c b, ∀ s : Fin 3, ∃ v : Good n c b, Side n s v.val ∧ Path u v

private def corner (p : Cell) (k : Fin 3) : Cell :=
  if k = 0 then p else if k = 1 then (p.1 + 1, p.2) else (p.1, p.2 + 1)

private def maj (f : Fin 3 → Bool) : Bool := if f 0 = f 1 then f 0 else f 2
private def shrink (c : Cell → Bool) (p : Cell) : Bool := maj (c ∘ corner p)

private theorem two_vote : ∀ (f : Fin 3 → Bool) (i j : Fin 3), i ≠ j → f i = f j → maj f = f i := by
  unfold maj; decide
private theorem common_vote : ∀ (f g : Fin 3 → Bool) (b : Bool), maj f = b → maj g = b →
    ∃ k, f k = b ∧ g k = b := by unfold maj; decide
private theorem other_vote : ∀ (f : Fin 3 → Bool) (b : Bool), maj f = b → ∀ k : Fin 3,
    ∃ j, j ≠ k ∧ f j = b := by unfold maj; decide

private theorem inside_corner {n p} (hp : Inside n p) (k : Fin 3) :
    Inside (n + 1) (corner p k) := by
  fin_cases k <;> simp [corner, Inside] at * <;> omega
private theorem corners_near (p : Cell) (i j : Fin 3) : Near (corner p i) (corner p j) := by
  fin_cases i <;> fin_cases j <;> simp [corner, Near] <;> omega
private theorem translate_near {p q : Cell} (h : Near p q) (k : Fin 3) :
    Near (corner p k) (corner q k) := by
  fin_cases k <;> simp [corner, Near] at * <;> omega
private theorem bases_near {p q : Cell} {i j : Fin 3} (h : corner p i = corner q j) : Near p q := by
  have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> simp [corner, Near] at * <;> omega

private theorem side_down {n p} {k s : Fin 3} (hp : Inside n p) (h : Side (n + 1) s (corner p k)) :
    Side n s p := by fin_cases s <;> fin_cases k <;> simp [Side, corner, Inside] at * <;> omega
private theorem side_up {n p} {s : Fin 3} (h : Side n s p) :
    ∃ k : Fin 3, ∀ j, j ≠ k → Side (n + 1) s (corner p j) := by
  fin_cases s
  · refine ⟨1, ?_⟩; intro j hj; fin_cases j <;> simp_all [Side, corner]
  · refine ⟨2, ?_⟩; intro j hj; fin_cases j <;> simp_all [Side, corner]
  · refine ⟨0, ?_⟩; intro j hj; fin_cases j <;> simp_all [Side, corner] <;> omega

-- Each distinct adjacent pair lies in one upward-pointing triple of the large board.
private theorem edge_face {n : ℕ} {u v : Cell} (hu : Inside (n + 1) u) (hv : Inside (n + 1) v)
    (hn : u ≠ v) (ha : Near u v) : ∃ p, Inside n p ∧ ∃ i j : Fin 3, i ≠ j ∧ corner p i = u ∧
      corner p j = v := by
  obtain ⟨x, y⟩ := u; obtain ⟨z, w⟩ := v
  simp only [Inside, Near] at hu hv ha
  rcases lt_trichotomy x z with h | h | h
  · by_cases e : y = w
    · exact ⟨(x, y), by unfold Inside; dsimp; omega, 0, 1, by decide, rfl, by simp [corner]; omega⟩
    · exact ⟨(x, w), by unfold Inside; dsimp; omega, 2, 1, by decide, by simp [corner]; omega,
        by simp [corner]; omega⟩
  · subst z
    rcases lt_or_gt_of_ne (show y ≠ w from fun e => hn (congrArg (Prod.mk x) e)) with l | l
    · exact ⟨(x, y), by unfold Inside; dsimp; omega, 0, 2, by decide, rfl, by simp [corner]; omega⟩
    · exact ⟨(x, w), by unfold Inside; dsimp; omega, 2, 0, by decide, by simp [corner]; omega, rfl⟩
  · by_cases e : y = w
    · exact ⟨(z, w), by unfold Inside; dsimp; omega, 1, 0, by decide, by simp [corner]; omega, rfl⟩
    · exact ⟨(z, y), by unfold Inside; dsimp; omega, 1, 2, by decide, by simp [corner]; omega,
        by simp [corner]; omega⟩

private def InFace {n c b} (u : Good (n + 1) c b) (P : Good n (shrink c) b) :=
  ∃ k, corner P.val k = u.val

private theorem face_for_edge {n c b} {u v : Good (n + 1) c b} (hn : u ≠ v) (h : Near u.val v.val) :
    ∃ P : Good n (shrink c) b, InFace u P ∧ InFace v P := by
  obtain ⟨p, hp, i, j, hij, hi, hj⟩ :=
    edge_face u.property.1 v.property.1 (fun e => hn (Subtype.ext e)) h
  have ci : (c ∘ corner p) i = b := (congrArg c hi).trans u.property.2
  have cj : (c ∘ corner p) j = b := (congrArg c hj).trans v.property.2
  exact ⟨⟨p, hp, (two_vote _ i j hij (ci.trans cj.symm)).trans ci⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩

private theorem shared {n c b} {u : Good (n + 1) c b} {P Q : Good n (shrink c) b}
    (h : InFace u P) (k : InFace u Q) : Near P.val Q.val := by
  obtain ⟨i, hi⟩ := h; obtain ⟨j, hj⟩ := k; exact bases_near (hi.trans hj.symm)

private theorem down_path {n c b} {u v : Good (n + 1) c b} (path : Path u v)
    {P Q : Good n (shrink c) b} (hu : InFace u P) (hv : InFace v Q) : Path P Q := by
  induction path generalizing Q with
  | refl => exact Path.refl.step _ (shared hu hv)
  | @step v path w edge ih =>
    by_cases same : v = w
    · subst w; exact ih hv
    obtain ⟨T, ht, hw⟩ := face_for_edge same edge
    exact (ih ht).step _ (shared hw hv)

private theorem down {n c b} (h : HasY (n + 1) c b) : HasY n (shrink c) b := by
  classical
  obtain ⟨u, reach⟩ := h
  have incident (v : Good (n + 1) c b) (hv : Path u v) : ∃ P, InFace v P := by
    by_contra! hno
    have isolated (w : Good (n + 1) c b) (hvw : Path v w) : v = w := by
      induction hvw with
      | refl => rfl
      | step _ w e ih =>
        subst_vars; by_contra hne
        exact (face_for_edge hne e).elim fun P h => hno P h.1
    have onAll (s : Fin 3) : Side (n + 1) s v.val := by
      obtain ⟨w, hw, path⟩ := reach s
      exact isolated w (hv.symm.trans path) ▸ hw
    have ha := onAll 0; have hb := onAll 1; have hc := onAll 2
    simp [Side] at ha hb hc; omega
  obtain ⟨P, hp⟩ := incident u .refl
  refine ⟨P, fun s => ?_⟩
  obtain ⟨v, hs, path⟩ := reach s
  obtain ⟨Q, hq⟩ := incident v path
  obtain ⟨k, hk⟩ := hq
  exact ⟨Q, side_down Q.property.1 (hk ▸ hs), down_path path hp ⟨k, hk⟩⟩

private theorem up_path {n c b} {P Q : Good n (shrink c) b} (path : Path P Q)
    {i j : Fin 3} (hi : c (corner P.val i) = b) (hj : c (corner Q.val j) = b) :
    Path (⟨corner P.val i, inside_corner P.property.1 i, hi⟩ : Good (n + 1) c b)
      ⟨corner Q.val j, inside_corner Q.property.1 j, hj⟩ := by
  induction path generalizing j with
  | refl => exact Path.refl.step _ (corners_near _ _ _)
  | @step T path W edge ih =>
    obtain ⟨k, ht, hw⟩ := common_vote _ _ b T.property.2 W.property.2
    exact ((ih ht).step (⟨_, inside_corner W.property.1 k, hw⟩ : Good (n + 1) c b)
      (translate_near edge k)).step _ (corners_near _ _ _)

private theorem up {n c b} (h : HasY n (shrink c) b) : HasY (n + 1) c b := by
  obtain ⟨P, reach⟩ := h
  obtain ⟨k, _, hk⟩ := other_vote _ b P.property.2 0
  refine ⟨⟨corner P.val k, inside_corner P.property.1 k, hk⟩, fun s => ?_⟩
  obtain ⟨Q, hs, path⟩ := reach s
  obtain ⟨j, hj⟩ := side_up hs
  obtain ⟨a, ha, hc⟩ := other_vote _ b Q.property.2 j
  exact ⟨⟨corner Q.val a, inside_corner Q.property.1 a, hc⟩, hj a ha, up_path path hk hc⟩

/-- **Exactly one colour wins on a filled Y board.** For every blue/yellow colouring of the
triangular hexagonal board with $n+1$ cells on a side, there is exactly one colour whose cells
contain a connected region meeting all three sides. This is uniqueness of the colour, not of
a choice of connecting paths or of a witnessing subset of cells.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 1.2.8, pp. 24–26, gives existence and
exclusivity of the winning color on a filled triangular board; the proof reduces to one
cell. The coordinate statement for all side lengths $n+1$ and the common-cell path predicate
are verified here. -/
theorem existsUnique_winning_color (n : ℕ) (c : Cell → Bool) : ∃! b, HasY n c b := by
  induction n generalizing c with
  | zero =>
    refine ⟨c (0, 0), ⟨⟨(0, 0), by unfold Inside; decide, rfl⟩, fun s => ⟨_, ?_, Path.refl⟩⟩, ?_⟩
    · fin_cases s <;> simp [Side]
    · rintro b ⟨u, _⟩; have h := u.property.1; obtain ⟨⟨x, y⟩, _, hc⟩ := u
      dsimp [Inside] at h hc; have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst_vars; rfl
  | succ n ih =>
    obtain ⟨b, hb, uniq⟩ := ih (shrink c)
    exact ⟨b, up hb, fun b' hb' => uniq b' (down hb')⟩

end MathlibExt.GameTheory.GameOfY
