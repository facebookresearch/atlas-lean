/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Dist
public import Mathlib.Logic.Relation
public import MathlibExt.GameTheory.SpragueGrundy
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases

/-!
# Penults of Impartial Tic and Impartial Tak

Statements from Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda,
*The Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1 (arXiv:2408.01837).

Both games place identical tokens on the empty cells of an `n × n` board (`Fin n × Fin n`). A
position is the finite set of occupied cells; the game has ended when the predicate `ended`
holds (Impartial Tic: some row or column is full, `ticEnded`; Impartial Tak: the tokens contain an
orthogonal path from an edge to the opposite edge, `takHasRoad`). Definition 1.1 of the paper
(terminal, ult, penult) becomes `placementTerminal`, `placementUlt`, `placementPenult`, and
normal play (the player unable to move loses) becomes `placementFirstPlayerWins`, the
negation of `SpragueGrundy.IsP` for the adapter `placementGame`. Penults of the
dual of Impartial Tic (tokens removed instead of placed) are complements of Impartial Tic
penults, so their token count is `(Finset.univ \ S).card`.

For Impartial Tak, a move outside a set that contains every occupied edge cell after the move
and is closed under adjacency to the occupied cells cannot turn a nonterminal position into an
ult without the position already having a terminal option. This is a cut criterion for ruling out
penults.

On the `5 × 5` board the first player wins by taking the center and replying with a half-turn
mirror move unless an immediate road is available. A bitboard flood fill detects roads. A
kernel-checked certificate covers the 4,096 center-containing symmetric masks by safe caps
and obstructions to the mirror reply.

## References

* Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda,
  [*The Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*](https://math.colgate.edu/~integers/zg1/zg1.pdf),
  INTEGERS 25 (2025), Article G1, pp. 1–18, Definitions 1 and 2,
  Propositions 3 (pp. 4–5, Figure 4) and 10.
* The road contraction adapts the former `road_after_reply` in
  `MathlibExt.GameTheory.PenultsOfTak.WeightedCrossBound`, in the proof of
  `impartialTak_penult_card_ge_weightedCross`.
* `takHasRoad_of_full_row` was originally proved in
  `MathlibExt.GameTheory.PenultsOfTak.LargestPenult`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Terminal positions of a placement game.** Let $\alpha$ be a finite set of cells and let $E$
be a predicate on subsets of $\alpha$, the condition under which play has ended. A position
$S \subseteq \alpha$ (the set of occupied cells) is terminal when $E(S)$ holds or $S = \alpha$:
play has ended, or every cell is occupied. These are the positions with no options.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Definition 1.1 (terminal positions). -/
public def placementTerminal {α : Type*} [Fintype α] (ended : Finset α → Prop)
    (S : Finset α) : Prop :=
  ended S ∨ S = Finset.univ

/-- **Ults of a placement game.** Let $\alpha$ be a finite set of cells and let $E$ be a predicate
on subsets of $\alpha$, the condition under which play has ended. A position $S \subseteq \alpha$
is an ult when it is not terminal but has a terminal option: $S$ is not terminal, and there is a
cell $c \notin S$ such that $S \cup \{c\}$ is terminal.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Definition 1.1 (ults). -/
public def placementUlt {α : Type*} [Fintype α] [DecidableEq α] (ended : Finset α → Prop)
    (S : Finset α) : Prop :=
  ¬ placementTerminal ended S ∧ ∃ c ∉ S, placementTerminal ended (insert c S)

/-- **Penults of a placement game.** Let $\alpha$ be a finite set of cells and let $E$ be a
predicate on subsets of $\alpha$, the condition under which play has ended. A position
$S \subseteq \alpha$ is a penult when it is not terminal and all of its options are ults: $S$ is
not terminal, and $S \cup \{c\}$ is an ult for every cell $c \notin S$.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Definition 1.1 (penults). -/
public def placementPenult {α : Type*} [Fintype α] [DecidableEq α] (ended : Finset α → Prop)
    (S : Finset α) : Prop :=
  ¬ placementTerminal ended S ∧ ∀ c ∉ S, placementUlt ended (insert c S)

/-- **The placement game.** Let $\alpha$ be a finite set of cells and let $E$ be a predicate on
subsets of $\alpha$, the condition under which play has ended. The placement game is the impartial
game whose positions are the subsets $S \subseteq \alpha$ (the occupied cells), starting from the
empty board $\emptyset$. If $E(S)$ holds there are no moves from $S$; otherwise the moves from $S$
lead to the positions $S \cup \{c\}$ with $c \notin S$. The rank of $S$ is the number
$|\alpha| - |S|$ of empty cells.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Section 1 (normal-play impartial placement games). -/
public noncomputable abbrev placementGame (α : Type) [Fintype α] [DecidableEq α]
    (ended : Finset α → Prop) : SpragueGrundy.ImpartialGame where
  Pos := Finset α
  eqDec := inferInstance
  moves := fun T =>
    @ite _ (ended T) (Classical.propDecidable _) ∅ ((Finset.univ \ T).image fun c => insert c T)
  rank := fun T => Fintype.card α - T.card
  rank_lt := by
    intro p q hq
    split_ifs at hq with h
    · simp at hq
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
      have hc' : c ∉ p := (Finset.mem_sdiff.mp hc).2
      have h1 := Finset.card_insert_of_notMem hc'
      have h2 : p.card < Fintype.card α := Finset.card_lt_univ_of_notMem hc'
      omega
  start := ∅

/-- **Moves of a placement game.** Let $\alpha$ be a finite set of cells and $E$ a predicate on
subsets of $\alpha$ saying when play has ended. In the placement game on $\alpha$ with end
predicate $E$, a position $T$ is a move from a position $S$ if and only if $E(S)$ fails and
$T = S \cup \{c\}$ for some cell $c \notin S$.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Section 1 (normal-play impartial placement games). -/
public theorem mem_placementGame_moves {α : Type} [Fintype α] [DecidableEq α]
    (ended : Finset α → Prop) (S T : Finset α) :
    T ∈ (placementGame α ended).moves S ↔ ¬ ended S ∧ ∃ c ∉ S, insert c S = T := by
  simp only [placementGame]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **First-player win in a placement game.** Let $\alpha$ be a finite set of cells and $E$ a
predicate on subsets of $\alpha$ saying when play has ended. The player to move from a position
$S \subseteq \alpha$ wins the placement game on $\alpha$ with end predicate $E$ when $S$ is not a
P-position of that game under normal play, in which the player unable to move loses.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Section 1 (normal-play impartial games) and Section 4 (winning strategies). -/
public def placementFirstPlayerWins {α : Type} [Fintype α] [DecidableEq α]
    (ended : Finset α → Prop) (S : Finset α) : Prop :=
  ¬ SpragueGrundy.IsP (placementGame α ended) S

/-- **Normal-play recursion for placement games.** Let $\alpha$ be a finite set of cells and $E$ a
predicate on subsets of $\alpha$ saying when play has ended. In the placement game on $\alpha$
with end predicate $E$, the player to move from a position $S \subseteq \alpha$ wins if and only
if $E(S)$ fails and there is a cell $c \notin S$ such that the player to move from $S \cup \{c\}$
does not win.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Section 1 (normal-play impartial games). -/
public theorem placementFirstPlayerWins_iff {α : Type} [Fintype α] [DecidableEq α]
    (ended : Finset α → Prop) (S : Finset α) :
    placementFirstPlayerWins ended S ↔
      ¬ ended S ∧ ∃ c ∉ S, ¬ placementFirstPlayerWins ended (insert c S) := by
  unfold placementFirstPlayerWins
  rw [SpragueGrundy.isP_iff]
  constructor
  · intro h
    obtain ⟨q, hq⟩ := not_forall.mp h
    obtain ⟨hq, hP⟩ := not_forall.mp hq
    obtain ⟨he, c, hc, rfl⟩ := (mem_placementGame_moves ended S q).mp hq
    exact ⟨he, c, hc, hP⟩
  · rintro ⟨he, c, hc, hP⟩ h
    exact h (insert c S) ((mem_placementGame_moves ended S _).mpr ⟨he, c, hc, rfl⟩)
      (not_not.mp hP)

/-- **The full board is terminal.** Let $\alpha$ be a finite set of cells. For every predicate $E$
on subsets of $\alpha$, the full board $\alpha$ is a terminal position of the placement game with
ending condition $E$.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Definition 1.1 (a position with no options is terminal). -/
public theorem placementTerminal_univ {α : Type*} [Fintype α] (ended : Finset α → Prop) :
    placementTerminal ended Finset.univ :=
  Or.inr rfl

/-- **End of Impartial Tic.** Write the cells of the $n \times n$ board as pairs $(r, c)$ (row,
column) in $\{0, \dots, n-1\}^2$. Impartial Tic has ended at a set $S$ of occupied cells when some
row or some column is full: there is a row $r$ with $(r, c) \in S$ for every column $c$, or there
is a column $c$ with $(r, c) \in S$ for every row $r$.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Section 1 (rules of Impartial Tic). -/
public def ticEnded (n : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  (∃ r, ∀ c, (r, c) ∈ S) ∨ ∃ c, ∀ r, (r, c) ∈ S

/-- **Impartial Tic has not ended on the empty board.** For $n \ge 1$, play of Impartial Tic has
not ended on the empty $n \times n$ board: no row and no column is full.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Section 1 (rules of Impartial Tic). -/
public theorem not_ticEnded_empty {n : ℕ} (hn : 1 ≤ n) : ¬ ticEnded n ∅ := by
  rintro (⟨r, h⟩ | ⟨c, h⟩)
  · exact Finset.notMem_empty _ (h ⟨0, hn⟩)
  · exact Finset.notMem_empty _ (h ⟨0, hn⟩)

/-- **Orthogonal adjacency.** Two cells $p = (p_1, p_2)$ and $q = (q_1, q_2)$ of the $n \times n$
board $\{0, \dots, n-1\}^2$, written as (row, column), are orthogonally adjacent when they lie in
the same row and their columns differ by $1$ ($p_1 = q_1$ and $|p_2 - q_2| = 1$), or they lie in
the same column and their rows differ by $1$ ($p_2 = q_2$ and $|p_1 - q_1| = 1$).

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Section 1 (orthogonal paths in Impartial Tak). -/
public def takAdjacent {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  (p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)) ∨
    (p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1))

/-- **Roads in Impartial Tak.** Write the cells of the $n \times n$ board as pairs (row, column)
in $\{0, \dots, n-1\}^2$. Impartial Tak has ended at a set $S$ of occupied cells when the tokens
contain an orthogonal path from an edge of the board to the opposite edge: there are a token
$a \in S$ and a cell $b$ joined by a sequence $a = p_0, p_1, \dots, p_k = b$ with $k \ge 0$, in
which each $p_{i+1}$ is a token in $S$ orthogonally adjacent to $p_i$, such that $a$ lies in the
first column and $b$ in the last column, or $a$ lies in the first row and $b$ in the last row.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Section 1 (rules of Impartial Tak). -/
public def takHasRoad {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∃ a ∈ S, ∃ b, Relation.ReflTransGen (fun p q => takAdjacent p q ∧ q ∈ S) a b ∧
    (((a.2 : ℕ) = 0 ∧ (b.2 : ℕ) + 1 = n) ∨ ((a.1 : ℕ) = 0 ∧ (b.1 : ℕ) + 1 = n))

/-- **The empty board has no Tak road.** For every $n$, the empty $n \times n$ board contains no
road of Impartial Tak.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Section 1 (rules of Impartial Tak). -/
public theorem not_takHasRoad_empty {n : ℕ} : ¬ takHasRoad (∅ : Finset (Fin n × Fin n)) := by
  rintro ⟨a, ha, -⟩
  exact Finset.notMem_empty a ha

/-- **A full row gives an Impartial Tak road.** Let $S \subseteq \{0,\ldots,n-1\}^2$ be the
occupied cells of an $n \times n$ board, and let $r \in \{0,\ldots,n-1\}$. If $(r,c) \in S$ for
all $c \in \{0,\ldots,n-1\}$, then $S$ contains a Tak road: the cells $(r,0),\ldots,(r,n-1)$
form an orthogonal path from the first column to the last. -/
public theorem takHasRoad_of_full_row {n : ℕ} {S : Finset (Fin n × Fin n)} (r : Fin n)
    (h : ∀ c, (r, c) ∈ S) : takHasRoad S := by
  have hn := r.isLt
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have walk (j : ℕ) (hj : j < n) : Relation.ReflTransGen
      (fun x y : Fin n × Fin n => takAdjacent x y ∧ y ∈ S) (r, first) (r, ⟨j, hj⟩) := by
    induction j with
    | zero => exact .refl
    | succ i ih => exact (ih (by omega)).tail ⟨Or.inl ⟨rfl, Or.inl rfl⟩, h _⟩
  exact ⟨(r, first), h _, (r, last), walk _ _, Or.inl ⟨rfl, by dsimp [last]; omega⟩⟩

/-- **Grid adjacency as unit distance.** On the $n \times n$ board, cells $p$ and $q$ are
orthogonally adjacent if and only if $|p_1 - q_1| + |p_2 - q_2| = 1$, using the ordinary
absolute differences of their natural-number coordinates. -/
public theorem takAdjacent_iff_dist_eq_one {n : ℕ} {p q : Fin n × Fin n} :
    takAdjacent p q ↔ Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val = 1 := by
  simp only [takAdjacent, Fin.ext_iff, Nat.dist]
  omega

/-- **A cut obstructs an Impartial Tak penult.** Let $S$ be a position on the $n \times n$ board,
let $p \notin S$ be an empty cell, and let $A$ be a set of board cells. If $p \notin A$, every
edge cell of $S \cup \{p\}$ belongs to $A$, and every cell of $S \cup \{p\}$ adjacent to a cell
in $A$ also belongs to $A$, then $S$ is not a penult. Here an edge cell has at least one coordinate
in the first or last row or column. -/
public theorem not_takPenult_of_cut {n : ℕ} {S : Finset (Fin n × Fin n)}
    {p : Fin n × Fin n} {A : Set (Fin n × Fin n)} (hp : p ∉ S) (hpA : p ∉ A)
    (hedge : ∀ x ∈ insert p S,
      x.1.val = 0 ∨ x.1.val + 1 = n ∨ x.2.val = 0 ∨ x.2.val + 1 = n → x ∈ A)
    (hclosed : ∀ x ∈ A, ∀ y ∈ insert p S, takAdjacent x y → y ∈ A) :
    ¬ placementPenult takHasRoad S := by
  classical
  intro hS
  obtain ⟨q, hq, hterminal⟩ := (hS.2 p hp).2
  have hqS : q ∉ S := fun h => hq (Finset.mem_insert_of_mem h)
  have hroad : takHasRoad (insert q (insert p S)) := by
    rcases hterminal with h | h
    · exact h
    rw [h]
    exact takHasRoad_of_full_row p.1 (fun _ => Finset.mem_univ _)
  -- Collapse the side containing p to the reply q; edges either survive or contract.
  let f (x : Fin n × Fin n) := if x ∈ A then x else q
  have hmem {x} (hx : x ∈ insert q (insert p S)) : f x ∈ insert q S := by
    by_cases hxA : x ∈ A
    · rw [show f x = x by simp [f, hxA]]
      simp only [Finset.mem_insert] at hx ⊢
      exact hx.imp_right (fun h => h.resolve_left (fun e => hpA (e ▸ hxA)))
    · simp [f, hxA]
  have hfix {x y} (hx : x ∈ A) (hy : y ∈ insert q (insert p S)) (hxy : takAdjacent x y) :
      f y = y := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simp [f]
    · simp [f, hclosed x hx y hy hxy]
  have hfixEdge {x} (hx : x ∈ insert q (insert p S))
      (hxE : x.1.val = 0 ∨ x.1.val + 1 = n ∨ x.2.val = 0 ∨ x.2.val + 1 = n) : f x = x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [f]
    · simp [f, hedge x hx hxE]
  obtain ⟨a, ha, b, path, ends⟩ := hroad
  have walk {z} (w : Relation.ReflTransGen
      (fun x y => takAdjacent x y ∧ y ∈ insert q (insert p S)) a z) :
      z ∈ insert q (insert p S) ∧ Relation.ReflTransGen
        (fun x y => takAdjacent x y ∧ y ∈ insert q S) (f a) (f z) := by
    induction w with
    | refl => exact ⟨ha, .refl⟩
    | @tail x y _ step ih =>
      obtain ⟨hxy, hy⟩ := step
      obtain ⟨hx, prev⟩ := ih
      refine ⟨hy, ?_⟩
      by_cases hxA : x ∈ A
      · have e := hfix hxA hy hxy
        exact prev.tail ⟨by simpa only [e, f, ite_eq_left hxA] using hxy, hmem hy⟩
      by_cases hyA : y ∈ A
      · have hyx : takAdjacent y x := by
          simpa only [takAdjacent_iff_dist_eq_one, Nat.dist_comm] using hxy
        have e := hfix hyA hx hyx
        exact prev.tail ⟨by simpa only [e, f, ite_eq_left hyA] using hxy, hmem hy⟩
      · simpa only [f, ite_eq_right hxA, ite_eq_right hyA] using prev
  have ea := hfixEdge ha (by tauto)
  have eb := hfixEdge (walk path).1 (by tauto)
  have hprev : takHasRoad (insert q S) :=
    ⟨a, ea ▸ hmem ha, b, by simpa only [ea, eb] using (walk path).2, ends⟩
  exact (hS.2 q hqS).1 (.inl hprev)

/-- **Weights of the Weighted Cross.** For natural numbers $a$ and $b$, the weight $w(a, b)$ is
$0$ if $a, b \in \{0, 4\}$; otherwise it is $2$ if $a = 2$ and $1 \le b \le 3$, or $b = 2$ and
$1 \le a \le 3$; and it is $1$ in all other cases. On the $5 \times 5$ window $0 \le a, b \le 4$
this puts weight $0$ at the four corners, $2$ on the central plus (the centre $(2, 2)$ and its
four orthogonal neighbours) and $1$ elsewhere.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Figure 10 (c) (the Weighted Cross; arXiv:2408.01837v1, Figure 7 (c)). -/
public def weightedCrossWeight (a b : ℕ) : ℕ :=
  if (a = 0 ∨ a = 4) ∧ (b = 0 ∨ b = 4) then 0
  else if (a = 2 ∧ 1 ≤ b ∧ b ≤ 3) ∨ (b = 2 ∧ 1 ≤ a ∧ a ≤ 3) then 2 else 1

/-- **Total weight of the Weighted Cross.** The weights $w(a, b)$ of the Weighted Cross over the
$5 \times 5$ window sum to $26$: $\sum_{a=0}^{4} \sum_{b=0}^{4} w(a, b) = 26$.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Figure 10 (c) and Proposition 14 (coefficient `26`). -/
public theorem sum_weightedCrossWeight :
    ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 5, weightedCrossWeight a b = 26 := by
  decide

-- A line completed by two moves must contain the first move if the reply alone
-- would not complete it. Its original holes can only be the two played cells.
private theorem holes_on_completed_line {S : Finset (Fin 4 × Fin 4)} {p q : Fin 4 × Fin 4}
    (line : Fin 4 → Fin 4 × Fin 4) (coord : Fin 4 × Fin 4 → Fin 4)
    (hcoord : Function.LeftInverse coord line)
    (hfull : ∀ i, line i ∈ insert q (insert p S)) (hprev : ¬ ∀ i, line i ∈ insert q S) :
    (∃ i, line i = p) ∧ (Finset.univ.filter fun i => line i ∉ S).card ≤ 2 := by
  constructor
  · by_contra! h
    exact hprev fun i => by simpa [Finset.mem_insert, h i] using hfull i
  · suffices (Finset.univ.filter fun i => line i ∉ S) ⊆ {coord q, coord p} from
      (Finset.card_le_card this).trans Finset.card_le_two
    intro i hi
    have h := hfull i
    simp only [Finset.mem_insert, (Finset.mem_filter.mp hi).2, or_false] at h
    simpa only [Finset.mem_insert, Finset.mem_singleton, hcoord i] using
      h.imp (congrArg coord) (congrArg coord)

private theorem holes_through_move {S : Finset (Fin 4 × Fin 4)}
    (hS : placementPenult (ticEnded 4) S) {r c : Fin 4} (hp : (r, c) ∉ S) :
    (Finset.univ.filter fun j => (r, j) ∉ S).card ≤ 2 ∨
      (Finset.univ.filter fun i => (i, c) ∉ S).card ≤ 2 := by
  obtain ⟨q, hq, hterminal⟩ := (hS.2 (r, c) hp).2
  have hprev := (hS.2 q fun h => hq (Finset.mem_insert_of_mem h)).1
  have hfull : ticEnded 4 (insert q (insert (r, c) S)) := by
    rcases hterminal with h | h
    · exact h
    · exact Or.inl ⟨0, fun j => h ▸ Finset.mem_univ _⟩
  rcases hfull with ⟨i, hi⟩ | ⟨j, hj⟩
  · obtain ⟨⟨k, hk⟩, hcard⟩ := holes_on_completed_line (fun k => (i, k)) Prod.snd
      (fun _ => rfl) hi (fun h => hprev (Or.inl (Or.inl ⟨i, h⟩)))
    obtain rfl := (Prod.mk.inj hk).1
    exact Or.inl hcard
  · obtain ⟨⟨k, hk⟩, hcard⟩ := holes_on_completed_line (fun k => (k, j)) Prod.fst
      (fun _ => rfl) hj (fun h => hprev (Or.inl (Or.inr ⟨j, h⟩)))
    obtain rfl := (Prod.mk.inj hk).2
    exact Or.inr hcard

/-- **Dual Impartial Tic penults on the 4 × 4 board have at most 9 tokens.** If $S$ is a penult of
Impartial Tic on the $4 \times 4$ board, then at most $9$ cells of the board lie outside $S$.

In the dual of Impartial Tic, tokens are removed from a full board and play ends once some row or
column is empty; its penults are the sets of empty cells of Impartial Tic penults, so this says
that a penult of the dual game on the $4 \times 4$ board has at most $9$ tokens.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Proposition 4 (`integers-2025-G1-prop-4`). -/
public theorem impartialTic_dual_penult_card_le_of_four
    {S : Finset (Fin 4 × Fin 4)} (hS : placementPenult (ticEnded 4) S) :
    (Finset.univ \ S).card ≤ 9 := by
  let row (r : Fin 4) := Finset.univ.filter fun c => (r, c) ∉ S
  let col (c : Fin 4) := Finset.univ.filter fun r => (r, c) ∉ S
  have hrows : (Finset.univ \ S).card = ∑ r, (row r).card := by
    simp only [row, Finset.sdiff_eq_filter, Finset.card_filter, Fintype.sum_prod_type]
  have hcols : (Finset.univ \ S).card = ∑ c, (col c).card := by
    simp only [col, Finset.sdiff_eq_filter, Finset.card_filter, Fintype.sum_prod_type_right]
  by_cases hsmall : ∀ r, (row r).card ≤ 2
  · calc
      _ = ∑ r, (row r).card := hrows
      _ ≤ ∑ _ : Fin 4, 2 := Finset.sum_le_sum fun r _ => hsmall r
      _ ≤ 9 := by decide
  -- In a row with at least three holes, each hole lies in a column with at most two.
  -- Every other column has at most three holes since its cell in this row is occupied.
  obtain ⟨r, hr⟩ := not_forall.mp hsmall
  have hcol (c : Fin 4) : (col c).card + (if (r, c) ∉ S then 1 else 0) ≤ 3 := by
    by_cases hp : (r, c) ∉ S
    · simpa [hp] using Nat.succ_le_succ ((holes_through_move hS hp).resolve_left hr)
    · have hmiss : r ∉ col c := by simpa [col] using hp
      have hlt := Finset.card_lt_univ_of_notMem hmiss
      simpa [hp] using (Nat.le_of_lt_succ (show (col c).card < 4 from hlt))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun c _ => hcol c
  rw [Finset.sum_add_distrib, ← hcols, ← Finset.card_filter] at hsum
  change (Finset.univ \ S).card + (row r).card ≤ _ at hsum
  simp at hsum
  omega

/-! ### Winning on the five-by-five board -/

private abbrev TakFiveCell := Fin 5 × Fin 5
private abbrev TakFiveMask := BitVec 25
private def cellIndex : TakFiveCell ≃ Fin 25 := finProdFinEquiv

private def takBits (b : TakFiveMask) : Finset TakFiveCell :=
  Finset.univ.filter fun p => b.getLsbD (cellIndex p).val

@[local simp] private theorem mem_takBits (b : TakFiveMask) (p : TakFiveCell) :
    p ∈ takBits b ↔ b.getLsbD (cellIndex p).val = true := by simp [takBits]

private theorem takBits_injective : Function.Injective takBits := by
  intro b c h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let p := cellIndex.symm ⟨i, hi⟩
  have hp : (cellIndex p).val = i := congrArg Fin.val (cellIndex.apply_symm_apply _)
  have hm : p ∈ takBits b ↔ p ∈ takBits c := by rw [h]
  rw [mem_takBits, mem_takBits, hp] at hm
  exact Bool.eq_iff_iff.mpr hm

private theorem takBits_zero : takBits 0 = ∅ := by ext; simp

private def leftEdge : TakFiveMask := 0x108421
private def rightEdge : TakFiveMask := 0x1084210
private def topEdge : TakFiveMask := 0x1f
private def bottomEdge : TakFiveMask := 0x1f00000

private theorem edge_mem : ∀ p : TakFiveCell,
    (p ∈ takBits leftEdge ↔ p.2.val = 0) ∧ (p ∈ takBits rightEdge ↔ p.2.val + 1 = 5) ∧
    (p ∈ takBits topEdge ↔ p.1.val = 0) ∧ (p ∈ takBits bottomEdge ↔ p.1.val + 1 = 5) := by
  decide +kernel

-- A horizontal shift must not wrap into the adjacent row.
private def neighbors (r : TakFiveMask) : TakFiveMask :=
  ((r <<< (1 : Nat)) &&& ~~~leftEdge) ||| ((r >>> (1 : Nat)) &&& ~~~rightEdge) |||
    (r <<< (5 : Nat)) ||| (r >>> (5 : Nat))

private def nearIndex (i j : Fin 25) : Prop :=
  (1 ≤ j.val ∧ leftEdge.getLsbD j.val = false ∧ i.val = j.val - 1) ∨
  (rightEdge.getLsbD j.val = false ∧ i.val = j.val + 1) ∨
  (5 ≤ j.val ∧ i.val = j.val - 5) ∨ i.val = j.val + 5

private theorem nearIndex_iff : ∀ i j : Fin 25,
    nearIndex i j ↔ Nat.dist (cellIndex.symm i).1.val (cellIndex.symm j).1.val +
      Nat.dist (cellIndex.symm i).2.val (cellIndex.symm j).2.val = 1 := by
  unfold nearIndex
  decide +kernel

private theorem getBit_exists (r : TakFiveMask) (n : ℕ) :
    r.getLsbD n = true ↔ ∃ i : Fin 25, i.val = n ∧ r.getLsbD i.val = true := by
  exact ⟨fun h => ⟨⟨n, BitVec.lt_of_getLsbD h⟩, rfl, h⟩,
    fun ⟨_, hi, h⟩ => hi ▸ h⟩

private theorem nearIndex_test (r : TakFiveMask) (j : Fin 25) :
    (neighbors r).getLsbD j.val = true ↔ ∃ i : Fin 25, nearIndex i j ∧ r.getLsbD i.val = true := by
  simp only [neighbors, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, j.isLt, decide_true, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  rw [Nat.add_comm 1 j.val, Nat.add_comm 5 j.val, getBit_exists r (j.val - 1),
    getBit_exists r (j.val + 1), getBit_exists r (j.val - 5), getBit_exists r (j.val + 5)]
  simp only [or_assoc]
  unfold nearIndex
  constructor
  · rintro (⟨⟨h, i, hi, hb⟩, he⟩ | ⟨⟨i, hi, hb⟩, he⟩ | ⟨h, i, hi, hb⟩ | ⟨i, hi, hb⟩)
    · exact ⟨i, .inl ⟨h, he, hi⟩, hb⟩
    · exact ⟨i, .inr (.inl ⟨he, hi⟩), hb⟩
    · exact ⟨i, .inr (.inr (.inl ⟨h, hi⟩)), hb⟩
    · exact ⟨i, .inr (.inr (.inr hi)), hb⟩
  · rintro ⟨i, (⟨h, he, hi⟩ | ⟨he, hi⟩ | ⟨h, hi⟩ | hi), hb⟩
    · exact .inl ⟨⟨h, i, hi, hb⟩, he⟩
    · exact .inr (.inl ⟨⟨i, hi, hb⟩, he⟩)
    · exact .inr (.inr (.inl ⟨h, i, hi, hb⟩))
    · exact .inr (.inr (.inr ⟨i, hi, hb⟩))

private theorem mem_neighbors {r : TakFiveMask} {p : TakFiveCell} :
    p ∈ takBits (neighbors r) ↔ ∃ q ∈ takBits r, takAdjacent q p := by
  rw [mem_takBits, nearIndex_test]
  constructor
  · rintro ⟨i, hadj, hi⟩
    refine ⟨cellIndex.symm i, by simpa, takAdjacent_iff_dist_eq_one.mpr ?_⟩
    simpa using nearIndex_iff i (cellIndex p) |>.mp hadj
  · rintro ⟨q, hq, hadj⟩
    refine ⟨cellIndex q, (nearIndex_iff _ _).mpr ?_, (mem_takBits _ _).mp hq⟩
    simpa using takAdjacent_iff_dist_eq_one.mp hadj

private theorem mem_bits_or (b c : TakFiveMask) (p : TakFiveCell) :
    p ∈ takBits (b ||| c) ↔ p ∈ takBits b ∨ p ∈ takBits c := by simp

private theorem mem_bits_and (b c : TakFiveMask) (p : TakFiveCell) :
    p ∈ takBits (b &&& c) ↔ p ∈ takBits b ∧ p ∈ takBits c := by simp

private def floodStep (board r : TakFiveMask) : TakFiveMask := r ||| (board &&& neighbors r)

private theorem mem_floodStep (board r : TakFiveMask) (p : TakFiveCell) :
    p ∈ takBits (floodStep board r) ↔ p ∈ takBits r ∨
      (p ∈ takBits board ∧ ∃ q ∈ takBits r, takAdjacent q p) := by
  simp only [floodStep, mem_bits_or, mem_bits_and, mem_neighbors]

private theorem floodStep_subset (board r : TakFiveMask) :
    takBits r ⊆ takBits (floodStep board r) :=
  fun p hp => (mem_floodStep board r p).mpr (Or.inl hp)

-- Stop early once the reachable region stops growing.
private def flood (board : TakFiveMask) : ℕ → TakFiveMask → TakFiveMask
  | 0, r => r
  | fuel + 1, r =>
    let next := floodStep board r
    if r == next then r else flood board fuel next

private theorem flood_eq_iterate (board : TakFiveMask) (fuel : ℕ) (r : TakFiveMask) :
    flood board fuel r = (floodStep board)^[fuel] r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, flood]
    dsimp only
    split
    · rename_i h
      have hf : floodStep board r = r := (beq_iff_eq.mp h).symm
      rw [hf, Function.iterate_fixed hf]
    · exact ih _

private theorem flood_fixed (board : TakFiveMask) (fuel : ℕ) (r : TakFiveMask)
    (h : 25 - (takBits r).card ≤ fuel) :
    floodStep board (flood board fuel r) = flood board fuel r := by
  induction fuel generalizing r with
  | zero =>
    apply takBits_injective
    apply (floodStep_subset board r).antisymm _ |>.symm
    intro p _
    have hc : (takBits r).card = Fintype.card TakFiveCell := by
      have hh : (takBits r).card ≤ 25 := Finset.card_le_univ (takBits r)
      change (takBits r).card = 25
      omega
    rw [(takBits r).eq_univ_of_card hc]
    exact Finset.mem_univ _
  | succ n ih =>
    rw [flood]
    dsimp only
    split
    · exact (beq_iff_eq.mp (by assumption)).symm
    · rename_i hne
      apply ih
      have hstrict : takBits r ⊂ takBits (floodStep board r) :=
        (floodStep_subset board r).ssubset_of_ne fun e => hne (beq_iff_eq.mpr (takBits_injective e))
      have := Finset.card_lt_card hstrict
      omega

private def reachEdge (board edge : TakFiveMask) (p : TakFiveCell) : Prop :=
  ∃ q ∈ takBits (board &&& edge),
    Relation.ReflTransGen (fun a b => takAdjacent a b ∧ b ∈ takBits board) q p

private theorem flood_sound (board edge : TakFiveMask) (n : ℕ) (r : TakFiveMask)
    (hr : ∀ p ∈ takBits r, reachEdge board edge p) :
    ∀ p ∈ takBits (flood board n r), reachEdge board edge p := by
  induction n generalizing r with
  | zero => exact hr
  | succ n ih =>
    rw [flood]
    dsimp only
    split
    · exact hr
    · apply ih
      intro p hp
      rcases (mem_floodStep board r p).mp hp with hp | ⟨hp, q, hq, hqp⟩
      · exact hr p hp
      · obtain ⟨a, ha, path⟩ := hr q hq
        exact ⟨a, ha, path.tail ⟨hqp, hp⟩⟩

private theorem flood_seed (board : TakFiveMask) (n : ℕ) (r : TakFiveMask) :
    takBits r ⊆ takBits (flood board n r) := by
  induction n generalizing r with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [flood]
    dsimp only
    split
    · exact fun _ h => h
    · exact (floodStep_subset board r).trans (ih _)

private def fill (board edge : TakFiveMask) : TakFiveMask := flood board 25 (board &&& edge)

private theorem mem_fill (board edge : TakFiveMask) (p : TakFiveCell) :
    p ∈ takBits (fill board edge) ↔ reachEdge board edge p := by
  refine ⟨flood_sound _ _ _ _ (fun q hq => ⟨q, hq, .refl⟩) p, ?_⟩
  rintro ⟨q, hq, path⟩
  have hfix : floodStep board (fill board edge) = fill board edge :=
    flood_fixed _ _ _ (Nat.sub_le ..)
  induction path with
  | refl => exact flood_seed _ _ _ hq
  | tail _ step ih =>
    rw [← hfix]
    exact (mem_floodStep _ _ _).mpr (Or.inr ⟨step.2, _, ih, step.1⟩)

private theorem bits_hit (r e : TakFiveMask) :
    r &&& e ≠ 0 ↔ ∃ p ∈ takBits r, p ∈ takBits e := by
  rw [← takBits_injective.ne_iff, takBits_zero, ← Finset.nonempty_iff_ne_empty]
  simp only [Finset.Nonempty, mem_bits_and]

private theorem road_reaches_edge (b : TakFiveMask) :
    (fill b leftEdge &&& rightEdge ≠ 0 ∨ fill b topEdge &&& bottomEdge ≠ 0) ↔
      takHasRoad (takBits b) := by
  simp only [bits_hit, mem_fill, reachEdge, mem_bits_and]
  unfold takHasRoad
  constructor
  · rintro (⟨z, ⟨a, ⟨ha, he⟩, path⟩, hf⟩ | ⟨z, ⟨a, ⟨ha, he⟩, path⟩, hf⟩)
    · exact ⟨a, ha, z, path, .inl ⟨(edge_mem a).1.mp he, (edge_mem z).2.1.mp hf⟩⟩
    · exact ⟨a, ha, z, path, .inr ⟨(edge_mem a).2.2.1.mp he, (edge_mem z).2.2.2.mp hf⟩⟩
  · rintro ⟨a, ha, z, path, (⟨he, hf⟩ | ⟨he, hf⟩)⟩
    · exact .inl ⟨z, ⟨a, ⟨ha, (edge_mem a).1.mpr he⟩, path⟩, (edge_mem z).2.1.mpr hf⟩
    · exact .inr ⟨z, ⟨a, ⟨ha, (edge_mem a).2.2.1.mpr he⟩, path⟩, (edge_mem z).2.2.2.mpr hf⟩

/-- **Bitboard test for a road on a $5\times5$ Tak board.** Number the cells in row-major
order, starting at bit 0, and let the set bits of `b` give exactly the occupied cells of `S`.
Flooding from the occupied cells of the first column or first row, adding adjacent occupied
cells at each step, detects a road exactly when the flood meets the opposite edge after
25 steps. The column masks are `0x108421` and `0x1084210`, and the row masks are `0x1f`
and `0x1f00000`. -/
public theorem takHasRoad_iff_five_bitboard (b : BitVec 25) (S : Finset (Fin 5 × Fin 5))
    (hS : ∀ p : Fin 5 × Fin 5, p ∈ S ↔ b.getLsbD (p.2.val + 5 * p.1.val) = true) :
    takHasRoad S ↔
      let extend := fun r : BitVec 25 => r ||| (b &&&
        (((r <<< (1 : Nat)) &&& ~~~0x108421) ||| ((r >>> (1 : Nat)) &&& ~~~0x1084210) |||
          (r <<< (5 : Nat)) ||| (r >>> (5 : Nat))))
      (extend^[25] (b &&& 0x108421)) &&& 0x1084210 ≠ 0 ∨
        (extend^[25] (b &&& 0x1f)) &&& 0x1f00000 ≠ 0 := by
  have hs : S = takBits b := by
    ext p
    exact (hS p).trans (mem_takBits b p).symm
  rw [hs]
  exact (road_reaches_edge b).symm.trans (by
    simp only [fill, flood_eq_iterate]
    rfl)

private def road (b : TakFiveMask) : Bool :=
  (fill b leftEdge &&& rightEdge != 0) || (fill b topEdge &&& bottomEdge != 0)

private theorem road_iff (b : TakFiveMask) : road b = true ↔ takHasRoad (takBits b) := by
  rw [takHasRoad_iff_five_bitboard b (takBits b) (mem_takBits b)]
  simp only [road, Bool.or_eq_true, bne_iff_ne, fill, flood_eq_iterate]
  rfl

-- The middle bit is occupied; the high twelve bits are the reversal of the low twelve.
private def orbitBoard (m : BitVec 12) : TakFiveMask := (m.reverse ++ 1#1) ++ m

private def orbitIndex (i : Fin 25) : ℕ := min i.val i.rev.val

private theorem orbitIndex_lt (i : Fin 25) (hi : i ≠ 12) : orbitIndex i < 12 := by
  have hne : i.val ≠ 12 := fun h => hi (Fin.ext h)
  simp only [orbitIndex, Fin.val_rev]
  omega

private theorem sameOrbit : ∀ i j : Fin 25,
    orbitIndex i = orbitIndex j ↔ j = i ∨ j = i.rev := by
  unfold orbitIndex
  decide +kernel

private theorem orbit_bit (m : BitVec 12) (i : Fin 25) :
    (orbitBoard m).getLsbD i.val = (decide (i = 12) || m.getLsbD (orbitIndex i)) := by
  have hi := i.isLt
  have he : i = 12 ↔ i.val = 12 := Fin.ext_iff
  simp only [orbitBoard, orbitIndex, Fin.val_rev, BitVec.getLsbD_append, BitVec.getLsbD_reverse,
    BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_one, he]
  by_cases hlo : i.val < 12
  · have hne : i.val ≠ 12 := by omega
    have hmin : min i.val (24 - i.val) = i.val := min_eq_left (by omega)
    simp [hlo, hne, hmin]
  by_cases hc : i.val = 12
  · simp [hc]
  · have hhigh : ¬ i.val - 12 < 1 := by omega
    have hrev : i.val - 12 - 1 < 12 := by omega
    have hmin : min i.val (24 - i.val) = 24 - i.val := min_eq_right (by omega)
    have hsub : 12 - 1 - (i.val - 12 - 1) = 24 - i.val := by omega
    simp [hlo, hc, hhigh, hrev, hmin, hsub]

private def put (b : TakFiveMask) (i : Fin 25) : TakFiveMask := b ||| BitVec.twoPow 25 i.val

private theorem bits_put (b : TakFiveMask) (i : Fin 25) :
    takBits (put b i) = insert (cellIndex.symm i) (takBits b) := by
  ext p
  simp only [put, mem_takBits, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, i.isLt, decide_true,
    Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, ← Fin.ext_iff,
    cellIndex.eq_symm_apply]
  simp only [or_comm, eq_comm]

private def containsMask {n : ℕ} (a b : BitVec n) : Bool := (a &&& b) == a

private theorem containsMask_iff {n : ℕ} {a b : BitVec n} :
    containsMask a b = true ↔ ∀ i : ℕ, a.getLsbD i = true → b.getLsbD i = true := by
  simp only [containsMask, beq_iff_eq]
  constructor
  · intro h i hi
    have he := congrArg (fun m : BitVec n => m.getLsbD i) h
    simpa [hi] using he
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_and]
    cases ha : a.getLsbD i
    · rfl
    · simp [h i ha]

private theorem orbitBoard_mono {a b : BitVec 12} (hab : containsMask a b = true) :
    takBits (orbitBoard a) ⊆ takBits (orbitBoard b) := by
  intro p hp
  simp only [mem_takBits, orbit_bit, Bool.or_eq_true, decide_eq_true_eq] at hp ⊢
  exact hp.imp_right (containsMask_iff.mp hab _)

private theorem takHasRoad_mono_five {S T : Finset TakFiveCell} (hST : S ⊆ T) :
    takHasRoad S → takHasRoad T := by
  rintro ⟨a, ha, b, path, hends⟩
  refine ⟨a, hST ha, b, ?_, hends⟩
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, hST h.2⟩) a b path

private def addOrbit (b : BitVec 12) (i : Fin 25) : BitVec 12 :=
  b ||| BitVec.twoPow 12 (orbitIndex i)

private def eraseOrbit (b : BitVec 12) (i : Fin 25) : BitVec 12 :=
  b &&& ~~~(BitVec.twoPow 12 (orbitIndex i))

private theorem addOrbit_board (b : BitVec 12) {i : Fin 25} (hi : i ≠ 12) :
    takBits (orbitBoard (addOrbit b i)) =
      insert (cellIndex.symm i.rev) (insert (cellIndex.symm i) (takBits (orbitBoard b))) := by
  ext p
  simp only [Finset.mem_insert, mem_takBits, orbit_bit, addOrbit, BitVec.getLsbD_or,
    BitVec.getLsbD_twoPow, orbitIndex_lt i hi, decide_true, Bool.true_and, Bool.or_eq_true,
    decide_eq_true_eq, cellIndex.eq_symm_apply, sameOrbit]
  tauto

-- A board is admitted if it is contained in one of the safe masks. The other
-- list gives obstructions: inserting just one member of a missing pair in
-- an obstruction (leaving the mate empty) allows an immediate winning reply.
private def maxima : List (BitVec 12) :=
  [121, 299, 301, 313, 371, 373, 595, 598, 602, 615, 619, 621, 628, 632, 787, 803, 805,
    822, 826, 828, 853, 857, 1114, 1131, 1133, 1144, 1195, 1210, 1241, 1291, 1326, 1334,
    1338, 1340, 1357, 1363, 1365, 1366, 1369, 1383, 1388, 1396, 1427, 1443, 1458, 1489,
    1582, 1607, 1611, 1613, 1614, 1644, 1675, 1690, 1706, 1737, 1752, 1795, 1814, 1818,
    1830, 1861, 1862, 1884, 2233, 2343, 2357, 2358, 2389, 2483, 2513, 2599, 2605, 2606,
    2614, 2620, 2637, 2645, 2652, 2707, 2731, 2746, 2777]

private def obstructions : List (BitVec 12) :=
  [15, 23, 27, 29, 30, 110, 118, 122, 124, 132, 194, 224, 330, 361, 376, 392, 561,
    626, 775, 779, 781, 782, 809, 835, 850, 864, 896, 1073, 1138, 1321, 1553, 1569,
    1584, 1618, 1634, 1801, 1832, 2114, 2144, 2312, 2816, 3072]

private def admitted (b : BitVec 12) : Prop := ∃ m ∈ maxima, containsMask b m = true

private def oneAway (b : TakFiveMask) : Bool := (List.finRange 25).any fun i => road (put b i)

private def safeCheck (m : BitVec 12) : Bool := !(oneAway (orbitBoard m))

private def obstructionCheck (o : BitVec 12) : Bool := (List.finRange 25).all fun i =>
  !o.getLsbD (orbitIndex i) || oneAway (put (orbitBoard (eraseOrbit o i)) i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- The kernel reduces a road check for each inserted cell of every safe cap.
private theorem maxima_checked : maxima.all safeCheck = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Check the road-completing replies for both ends of each occupied orbit.
private theorem obstructions_checked : obstructions.all obstructionCheck = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- The disjointness check compares every obstruction against every safe cap.
private theorem separate_checked :
    obstructions.all (fun o => maxima.all (fun m => !containsMask o m)) = true := by decide +kernel

private def coverCheck (m : BitVec 12) : Bool :=
  maxima.any (fun s => containsMask m s) || obstructions.any (fun o => containsMask o m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- The low bits run through one block at a time, covering all 4,096 masks in the kernel.
private theorem cover_checked (hi : Fin 32) : ∀ lo : Fin 128,
    coverCheck (BitVec.ofNat 12 (hi.val * 128 + lo.val)) = true := by
  fin_cases hi <;> decide +kernel

private theorem orbit_cover (m : BitVec 12) :
    admitted m ∨ ∃ o ∈ obstructions, containsMask o m = true := by
  have hm := m.isLt
  change m.toNat < 4096 at hm
  let hi : Fin 32 := ⟨m.toNat / 128, by omega⟩
  let lo : Fin 128 := ⟨m.toNat % 128, Nat.mod_lt _ (by decide)⟩
  have h := cover_checked hi lo
  have hsum : hi.val * 128 + lo.val = m.toNat := by dsimp [hi, lo]; omega
  have ofNat_toNat : BitVec.ofNat 12 m.toNat = m := BitVec.eq_of_toNat_eq (by simp)
  rw [hsum, ofNat_toNat] at h
  simpa only [coverCheck, Bool.or_eq_true, List.any_eq_true, admitted] using h

private theorem no_road_after_admitted {m : BitVec 12} (hm : admitted m) (x : TakFiveCell) :
    ¬ takHasRoad (insert x (takBits (orbitBoard m))) := by
  obtain ⟨a, ha, hsub⟩ := hm
  have hsafe := List.all_eq_true.mp maxima_checked a ha
  have hno : oneAway (orbitBoard a) = false := by simpa [safeCheck] using hsafe
  intro hr
  have hroad := takHasRoad_mono_five (Finset.insert_subset_insert _ (orbitBoard_mono hsub)) hr
  have h : road (put (orbitBoard a) (cellIndex x)) = true := by
    apply (road_iff _).mpr
    simpa only [bits_put, Equiv.symm_apply_apply] using hroad
  have he : oneAway (orbitBoard a) = true :=
    List.any_eq_true.mpr ⟨cellIndex x, List.mem_finRange _, h⟩
  simp [hno] at he

private theorem response_of_obstruction {m o : BitVec 12} {i : Fin 25}
    (hm : admitted m) (ho : o ∈ obstructions) (hsub : containsMask o (addOrbit m i) = true) :
    ∃ x, takHasRoad (insert x (insert (cellIndex.symm i) (takBits (orbitBoard m)))) := by
  have hsep := List.all_eq_true.mp separate_checked o ho
  have hsub := containsMask_iff.mp hsub
  have oldBits (j : ℕ) (hj : j ≠ orbitIndex i) (h : o.getLsbD j = true) :
      m.getLsbD j = true := by
    simpa [addOrbit, BitVec.getLsbD_twoPow, Ne.symm hj] using hsub j h
  have hbit : o.getLsbD (orbitIndex i) = true := by
    by_contra! h
    obtain ⟨a, ha, hma⟩ := hm
    have hm' : containsMask o m = true := containsMask_iff.mpr fun j hj => by
      apply oldBits j _ hj
      rintro rfl
      exact h hj
    have hoa : containsMask o a = true := containsMask_iff.mpr fun j hj =>
      containsMask_iff.mp hma j (containsMask_iff.mp hm' j hj)
    have hna := List.all_eq_true.mp hsep a ha
    simp [hoa] at hna
  have hsmall : containsMask (eraseOrbit o i) m = true := by
    apply containsMask_iff.mpr
    intro j hj
    have hn : j < 12 := BitVec.lt_of_getLsbD hj
    simp only [eraseOrbit, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_twoPow,
      hn, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hj
    apply oldBits j _ hj.1
    rintro rfl
    simp [hn] at hj
  have hoc := List.all_eq_true.mp obstructions_checked o ho
  have h := List.all_eq_true.mp hoc i (List.mem_finRange i)
  have hw : oneAway (put (orbitBoard (eraseOrbit o i)) i) = true := by
    simpa [obstructionCheck, hbit] using h
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hw
  refine ⟨cellIndex.symm j, takHasRoad_mono_five ?_ ((road_iff _).mp hj)⟩
  rw [bits_put, bits_put]
  exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (orbitBoard_mono hsmall))

private theorem mirror_empty {m : BitVec 12} {i : Fin 25}
    (hi : cellIndex.symm i ∉ takBits (orbitBoard m)) :
    i ≠ 12 ∧ cellIndex.symm i.rev ∉ insert (cellIndex.symm i) (takBits (orbitBoard m)) := by
  have hn : i ≠ 12 := by
    rintro rfl
    exact hi (by simp only [mem_takBits, Equiv.apply_symm_apply, orbit_bit, decide_true,
      Bool.true_or])
  refine ⟨hn, ?_⟩
  have hnrev : i.rev ≠ 12 := by
    have h : ∀ i : Fin 25, i.rev = 12 → i = 12 := by decide
    exact fun hr => hn (h _ hr)
  have hne : i.rev ≠ i := by
    have h : ∀ i : Fin 25, i.rev = i → i = 12 := by decide
    exact fun hr => hn (h _ hr)
  have h := (sameOrbit i i.rev).mpr (.inr rfl)
  simp only [mem_takBits, Equiv.apply_symm_apply, orbit_bit, hn, decide_false,
    Bool.false_or] at hi
  simp only [Finset.mem_insert, not_or, mem_takBits, Equiv.apply_symm_apply, orbit_bit,
    hnrev, decide_false, Bool.false_or]
  exact ⟨cellIndex.symm.injective.ne hne, by simpa only [← h] using hi⟩

-- The game rank decreases after each legal mirror pair. An obstruction,
-- instead, has a road-completing reply even before the mate is inserted.
private theorem admitted_loses (b : BitVec 12) (hb : admitted b) :
    ¬ placementFirstPlayerWins takHasRoad (takBits (orbitBoard b)) := by
  suffices aux : ∀ n (m : BitVec 12), admitted m → (takBits (orbitBoard m)).card + n = 25 →
      ¬ placementFirstPlayerWins takHasRoad (takBits (orbitBoard m)) by
    have hcap : (takBits (orbitBoard b)).card ≤ 25 := Finset.card_le_univ _
    exact aux (25 - (takBits (orbitBoard b)).card) b hb (by omega)
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro m hm hn h
  obtain ⟨_, x, hx, hnext⟩ := (placementFirstPlayerWins_iff _ _).mp h
  let i := cellIndex x
  have hix : cellIndex.symm i = x := cellIndex.symm_apply_apply x
  have hfree : cellIndex.symm i ∉ takBits (orbitBoard m) := hix.symm ▸ hx
  obtain ⟨hi, hmir⟩ := mirror_empty hfree
  rw [hix] at hmir
  apply hnext
  apply (placementFirstPlayerWins_iff _ _).mpr
  refine ⟨no_road_after_admitted hm x, ?_⟩
  rcases orbit_cover (addOrbit m i) with hnew | ⟨o, ho, hosub⟩
  · refine ⟨cellIndex.symm i.rev, hmir, ?_⟩
    have hpair := addOrbit_board m hi
    rw [hix] at hpair
    rw [← hpair]
    have hc : (takBits (orbitBoard (addOrbit m i))).card = (takBits (orbitBoard m)).card + 2 := by
      rw [hpair, Finset.card_insert_of_notMem hmir, Finset.card_insert_of_notMem hx]
    have hcap : (takBits (orbitBoard (addOrbit m i))).card ≤ 25 := Finset.card_le_univ _
    exact ih (25 - (takBits (orbitBoard (addOrbit m i))).card) (by omega) _ hnew (by omega)
  · obtain ⟨y, hy⟩ := response_of_obstruction hm ho hosub
    rw [hix] at hy
    have hfree : y ∉ insert x (takBits (orbitBoard m)) := by
      intro hy'
      rw [Finset.insert_eq_of_mem hy'] at hy
      exact no_road_after_admitted hm x hy
    refine ⟨y, hfree, fun hw => ?_⟩
    exact ((placementFirstPlayerWins_iff _ _).mp hw).1 hy

/-- **The first player wins Impartial Tak on the $5 \times 5$ board.** Impartial Tak is the
impartial placement game on the $n \times n$ board in which the players alternately place a token
on an empty cell, play ends once the tokens contain a road, and the player unable to move loses.
On the $5 \times 5$ board the first player wins from the empty board.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Proposition 3 (`integers-2025-G1-prop-3`). -/
public theorem impartialTak_five_firstPlayerWins :
    placementFirstPlayerWins takHasRoad (∅ : Finset (Fin 5 × Fin 5)) := by
  have h : admitted 0 := ⟨121, by decide, by decide⟩
  have hcenter : takBits (orbitBoard 0) = {(2, 2)} := by decide +kernel
  have hwin := admitted_loses (0 : BitVec 12) h
  rw [hcenter] at hwin
  exact (placementFirstPlayerWins_iff _ _).mpr
    ⟨not_takHasRoad_empty, (2, 2), Finset.notMem_empty _, hwin⟩

end

end MetaMathlibExt
