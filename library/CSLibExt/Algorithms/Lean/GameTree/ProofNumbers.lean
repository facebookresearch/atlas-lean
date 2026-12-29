/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.KnuthMooreLowerBound
public import Mathlib.Data.ENat.Basic

/-! # Proof numbers: the leaves that decide a won or lost game tree

Every leaf of a game tree is won or lost for the first player, but not yet known. The first player
moves at some positions, where one won child suffices, and the second player at the others, where
all children must be won. How many leaves must be known to be sure that the root is won? That it is
lost? Which leaf should be examined first?

Two numbers, the proof and disproof numbers of proof-number search (see the references), are
computed from the leaves up: at a leaf $\mathrm{pn} = \mathrm{dn} = 1$; at a position of the first
player $\mathrm{pn}$ is the least $\mathrm{pn}$ of its children and $\mathrm{dn}$ the sum of their
$\mathrm{dn}$; at a position of the second player $\mathrm{pn}$ is the sum and $\mathrm{dn}$ the
least. They take values in $\{0, 1, 2, \dots\} \cup \{\infty\}$, with the least of no numbers equal
to $\infty$ and the sum of no numbers equal to $0$. A position of the first player without children
is lost, and a position of the second player without children is won.

* `proofNumber`, `disproofNumber`: the numbers $\mathrm{pn}$ and $\mathrm{dn}$.
* `ProvesWin`, `ProvesLoss`: the sets of labels whose leaves, when won (or lost), decide that the
  root is won (or lost).
* `IsMostProving`: the leaves reached by descending from the root to a child with the least
  $\mathrm{pn}$ at the positions of the first player and with the least $\mathrm{dn}$ at those of
  the second player.
* `proofNumber_eq_least`: when the labels of the leaves are pairwise distinct, $\mathrm{pn}$ is the
  least number of labels of a set that proves a win, and $\mathrm{dn}$ the least number of labels of
  a set that proves a loss.
* `nonempty_inter_of_provesWin_of_provesLoss`: every set that proves a win and every set that proves
  a loss have a common label.
* `isMostProving_mem_least`: when the labels of the leaves are pairwise distinct and both numbers
  are finite, the descent reaches a leaf, and every leaf it reaches lies in a smallest set that
  proves a win and in a smallest set that proves a loss; among the sets that prove a win and contain
  its label, the least number of other labels is $\mathrm{pn} - 1$, and among those that prove a
  loss and contain it, $\mathrm{dn} - 1$.
* `proofNumber_uniform`: in a tree with $k \ge 1$ children at every inner position and all leaves at
  depth $H$, with the first player at the root, $\mathrm{pn} = k^{\lfloor H/2 \rfloor}$ and
  $\mathrm{dn} = k^{\lceil H/2 \rceil}$.

**Reading.** Two numbers per position, computed from the leaves up, tell how far each result is from
being proved. When the labels are pairwise distinct and both numbers are finite, one leaf lies both
in a smallest set that proves a win and in a smallest set that proves a loss. Nothing is said on how
many leaves must be examined, on positions reached by several paths, on the total cost of a search,
on leaves of different costs, or on memory.

## References

* L. V. Allis, M. van der Meulen and H. J. van den Herik, *Proof-number search*, Artificial
  Intelligence 66 (1994) (not read; unverified).
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web
  draft, Example 11.10, pp. 213–214, <https://theory.cs.princeton.edu/complexity/book.pdf> (not
  read; unverified)
* Knuth and Moore, *An analysis of alpha-beta pruning*, Artificial Intelligence 6 (1975) (not read;
  unverified)
-/

@[expose] public section

open Finset
open Cslib.Algorithms.Lean.AlphaBeta

namespace Cslib.Algorithms.Lean.ProofNumbers

variable {ι : Type*}

mutual
/-- **Proof number.** For a finite game tree whose leaves carry labels, with the first player to
move at the root when $p$ is true and the second player when $p$ is false, the players alternating
from one level to the next, the proof number $\mathrm{pn}(t)$ in
$\{0, 1, 2, \dots\} \cup \{\infty\}$ is defined from the leaves up:

1. at a leaf, $\mathrm{pn}(t) = 1$;
2. at a position of the first player, $\mathrm{pn}(t)$ is the least proof number of its children,
   and $\infty$ when it has no children;
3. at a position of the second player, $\mathrm{pn}(t)$ is the sum of the proof numbers of its
   children, and $0$ when it has no children.

Source: the proof number of proof-number search: L. V. Allis, M. van der Meulen and H. J. van den
Herik, *Proof-number search*, Artificial Intelligence 66 (1994) (not read; unverified). -/
noncomputable def proofNumber : Bool → GameTree ι → ℕ∞
  | _, .leaf _ => 1
  | p, .node ts => proofNumberList p ts

/-- **Proof number of a list of children.** For a finite list of game trees whose leaves carry
labels, the children of a position of the first player when $p$ is true and of the second player
when $p$ is false: the least of their proof numbers with the second player to move, $\infty$ for the
empty list, when $p$ is true; the sum of their proof numbers with the first player to move, $0$ for
the empty list, when $p$ is false.

Source: introduced here as notation. -/
noncomputable def proofNumberList : Bool → List (GameTree ι) → ℕ∞
  | true, [] => ⊤
  | false, [] => 0
  | true, t :: ts => min (proofNumber false t) (proofNumberList true ts)
  | false, t :: ts => proofNumber true t + proofNumberList false ts
end

/-- **Disproof number.** For a finite game tree whose leaves carry labels, with the first player to
move at the root when $p$ is true and the second player when $p$ is false, the disproof number
$\mathrm{dn}(t)$ in $\{0, 1, 2, \dots\} \cup \{\infty\}$ is the proof number of the tree with the
roles of the two players exchanged. So $\mathrm{dn}(t) = 1$ at a leaf; at a position of the first
player $\mathrm{dn}(t)$ is the sum of the disproof numbers of its children, $0$ when it has no
children; at a position of the second player $\mathrm{dn}(t)$ is the least disproof number of its
children, $\infty$ when it has no children.

Source: the disproof number of proof-number search: L. V. Allis, M. van der Meulen and H. J. van den
Herik, *Proof-number search*, Artificial Intelligence 66 (1994) (not read; unverified). -/
noncomputable def disproofNumber (p : Bool) (t : GameTree ι) : ℕ∞ :=
  proofNumber (!p) t

/-- **A finite set of labels that proves a win in a game tree.** Let $t$ be a finite game tree whose
leaves carry labels, with the first player to move at the root when $p$ is true and the second
player when $p$ is false, the players alternating from one level to the next. For an assignment of
the values won and lost to the labels, a leaf is won when its label is, a position of the first
player is won when one of its children is won, and a position of the second player is won when all
its children are won; so a position of the first player without children is lost and a position of
the second player without children is won. A finite set $S$ of labels proves a win if the root is
won for every assignment in which every label of $S$ is won.

Source: introduced here. -/
def ProvesWin (p : Bool) (t : GameTree ι) (S : Finset ι) : Prop :=
  ∀ f : ι → Bool, (∀ i ∈ S, f i = true) → minimax p (t.map f) = true

/-- **A finite set of labels that proves a loss in a game tree.** Let $t$ be a finite game tree
whose leaves carry labels, with the first player to move at the root when $p$ is true and the second
player when $p$ is false, the players alternating from one level to the next, and leaves, positions
of the first player and positions of the second player won or lost as for a set that proves a win. A
finite set $S$ of labels proves a loss if the root is lost for every assignment in which every label
of $S$ is lost.

Source: introduced here. -/
def ProvesLoss (p : Bool) (t : GameTree ι) (S : Finset ι) : Prop :=
  ∀ f : ι → Bool, (∀ i ∈ S, f i = false) → minimax p (t.map f) = false

/-- **A leaf reached by the descent.** For a finite game tree whose leaves carry labels, with the
first player to move at the root when $p$ is true and the second player when $p$ is false, the label
$i$ is reached by the descent if it is the label of the root when the root is a leaf, or if the root
has a child $c$ such that $i$ is reached by the descent in $c$ and

1. at a position of the first player, the proof number of $c$ is the least proof number of the
   children;
2. at a position of the second player, the disproof number of $c$ is the least disproof number of
   the children.

When several children have the least number, each of them may be chosen, so the descent may reach
several leaves.

Source: the descent to a most-proving node of proof-number search: L. V. Allis, M. van der Meulen
and H. J. van den Herik, *Proof-number search*, Artificial Intelligence 66 (1994) (not read;
unverified). -/
inductive IsMostProving : Bool → GameTree ι → ι → Prop
  | leaf (p : Bool) (i : ι) : IsMostProving p (.leaf i) i
  | first {ts : List (GameTree ι)} {c : GameTree ι} {i : ι} (hc : c ∈ ts)
      (hmin : proofNumber false c = proofNumber true (.node ts)) (h : IsMostProving false c i) :
      IsMostProving true (.node ts) i
  | second {ts : List (GameTree ι)} {c : GameTree ι} {i : ι} (hc : c ∈ ts)
      (hmin : disproofNumber true c = disproofNumber false (.node ts))
      (h : IsMostProving true c i) : IsMostProving false (.node ts) i

/-! ### Values of positions with won and lost leaves -/

-- The indicator valuation of a set of leaves.
@[nolint docBlame]
private def ind [DecidableEq ι] (S : Finset ι) : ι → Bool := fun i ↦ decide (i ∈ S)

-- In `Bool`, a value at least `true` is `true`.
private theorem eq_true_of_le {a b : Bool} (h : a ≤ b) (ha : a = true) : b = true := by
  subst ha; revert h; cases b <;> decide

-- In `Bool`, a maximum is `true` exactly when one of the two values is.
private theorem max_eq_true_iff {a b : Bool} : max a b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

-- In `Bool`, a minimum is `true` exactly when both values are.
private theorem min_eq_true_iff {a b : Bool} : min a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

-- Enlarging the set of won leaves keeps a won position won.
private theorem won_mono [DecidableEq ι] {S S' : Finset ι} (h : S ⊆ S') (p : Bool)
    (t : GameTree ι) (hw : minimax p (t.map (ind S)) = true) :
    minimax p (t.map (ind S')) = true :=
  eq_true_of_le (minimax_map_mono (fun i ↦ by
    by_cases hi : i ∈ S
    · simp [ind, hi, h hi]
    · simp [ind, hi]) p t) hw

-- The same for a list of positions.
private theorem wonList_mono [DecidableEq ι] {S S' : Finset ι} (h : S ⊆ S') (p : Bool)
    (ts : List (GameTree ι)) (hw : minimaxList p (ts.map (GameTree.map (ind S))) = true) :
    minimaxList p (ts.map (GameTree.map (ind S'))) = true :=
  eq_true_of_le (minimaxList_map_mono (fun i ↦ by
    by_cases hi : i ∈ S
    · simp [ind, hi, h hi]
    · simp [ind, hi]) p ts) hw

-- A set proves a win exactly when the position is won with only its leaves won.
private theorem provesWin_iff [DecidableEq ι] {p : Bool} {t : GameTree ι} {S : Finset ι} :
    ProvesWin p t S ↔ minimax p (t.map (ind S)) = true := by
  refine ⟨fun h ↦ h _ fun i hi ↦ by simp [ind, hi], fun h f hf ↦ eq_true_of_le
    (minimax_map_mono (fun i ↦ ?_) p t) h⟩
  by_cases hi : i ∈ S <;> simp [ind, hi, hf]

mutual
-- Exchanging the players and the values of the leaves exchanges won and lost.
private theorem minimax_map_not :
    ∀ (p : Bool) (t : GameTree ι) (f : ι → Bool),
      minimax p (t.map f) = !(minimax (!p) (t.map fun i ↦ !f i))
  | _, .leaf i, f => by simp only [minimax_map_leaf, Bool.not_not]
  | p, .node ts, f => by
      rw [minimax_map_node, minimax_map_node]
      exact minimaxList_map_not p ts f

-- The same for a list of positions.
private theorem minimaxList_map_not :
    ∀ (p : Bool) (ts : List (GameTree ι)) (f : ι → Bool),
      minimaxList p (ts.map (GameTree.map f)) =
        !(minimaxList (!p) (ts.map (GameTree.map fun i ↦ !f i)))
  | true, [], _ => by simp [minimaxList]
  | false, [], _ => by simp [minimaxList]
  | true, t :: ts, f => by
      simp only [List.map_cons, minimaxList, Bool.not_true]
      rw [minimax_map_not false t f, minimaxList_map_not true ts f]
      simp only [Bool.not_false, Bool.not_true]
      generalize minimax true (t.map fun i ↦ !f i) = a
      generalize minimaxList false (ts.map (GameTree.map fun i ↦ !f i)) = b
      cases a <;> cases b <;> rfl
  | false, t :: ts, f => by
      simp only [List.map_cons, minimaxList, Bool.not_false]
      rw [minimax_map_not true t f, minimaxList_map_not false ts f]
      simp only [Bool.not_false, Bool.not_true]
      generalize minimax false (t.map fun i ↦ !f i) = a
      generalize minimaxList true (ts.map (GameTree.map fun i ↦ !f i)) = b
      cases a <;> cases b <;> rfl
end

-- A set proves a loss exactly when it proves a win with the players exchanged.
private theorem provesLoss_iff {p : Bool} {t : GameTree ι} {S : Finset ι} :
    ProvesLoss p t S ↔ ProvesWin (!p) t S := by
  constructor
  · intro h g hg
    have := h (fun i ↦ !g i) (fun i hi ↦ by simp [hg i hi])
    rw [minimax_map_not] at this
    simpa using this
  · intro h f hf
    have := h (fun i ↦ !f i) (fun i hi ↦ by simp [hf i hi])
    rw [minimax_map_not]
    simpa using this

/-! ### Lower and upper bounds -/

mutual
-- A set that makes the position won counts at least the proof number of leaves.
private theorem proofNumber_le_countP [DecidableEq ι] (S : Finset ι) :
    ∀ (p : Bool) (t : GameTree ι), minimax p (t.map (ind S)) = true →
      proofNumber p t ≤ ((leafValues t).countP (· ∈ S) : ℕ)
  | _, .leaf i, h => by
      rw [minimax_map_leaf] at h
      have hi : i ∈ S := by simpa [ind] using h
      simp [proofNumber, leafValues, hi]
  | p, .node ts, h => by
      rw [minimax_map_node] at h
      rw [proofNumber, leafValues]
      exact proofNumberList_le_countP S p ts h

-- The same for a list of positions.
private theorem proofNumberList_le_countP [DecidableEq ι] (S : Finset ι) :
    ∀ (p : Bool) (ts : List (GameTree ι)),
      minimaxList p (ts.map (GameTree.map (ind S))) = true →
      proofNumberList p ts ≤ ((leafValuesList ts).countP (· ∈ S) : ℕ)
  | true, [], h => by simp [minimaxList] at h
  | false, [], _ => by simp [proofNumberList]
  | true, t :: ts, h => by
      simp only [List.map_cons, minimaxList] at h
      rw [proofNumberList, leafValuesList, List.countP_append, Nat.cast_add]
      rcases max_eq_true_iff.1 h with h1 | h1
      · exact (min_le_left _ _).trans ((proofNumber_le_countP S false t h1).trans le_self_add)
      · exact (min_le_right _ _).trans
          ((proofNumberList_le_countP S true ts h1).trans le_add_self)
  | false, t :: ts, h => by
      simp only [List.map_cons, minimaxList] at h
      rw [proofNumberList, leafValuesList, List.countP_append, Nat.cast_add]
      have h' := min_eq_true_iff.1 h
      exact add_le_add (proofNumber_le_countP S true t h'.1)
        (proofNumberList_le_countP S false ts h'.2)
end

mutual
-- When the proof number is finite, some set of at most that many labels makes the position won.
private theorem exists_won_card_le [DecidableEq ι] :
    ∀ (p : Bool) (t : GameTree ι), proofNumber p t ≠ ⊤ →
      ∃ S : Finset ι, minimax p (t.map (ind S)) = true ∧ (S.card : ℕ∞) ≤ proofNumber p t
  | _, .leaf i, _ => ⟨{i}, by rw [minimax_map_leaf]; simp [ind], by simp [proofNumber]⟩
  | p, .node ts, h => by
      rw [proofNumber] at h ⊢
      obtain ⟨S, hS, hc⟩ := existsList_won_card_le p ts h
      exact ⟨S, by rw [minimax_map_node]; exact hS, hc⟩

-- The same for a list of positions.
private theorem existsList_won_card_le [DecidableEq ι] :
    ∀ (p : Bool) (ts : List (GameTree ι)), proofNumberList p ts ≠ ⊤ →
      ∃ S : Finset ι, minimaxList p (ts.map (GameTree.map (ind S))) = true ∧
        (S.card : ℕ∞) ≤ proofNumberList p ts
  | true, [], h => absurd rfl h
  | false, [], _ => ⟨∅, by simp [minimaxList], by simp⟩
  | true, t :: ts, h => by
      rw [proofNumberList] at h ⊢
      rcases le_total (proofNumber false t) (proofNumberList true ts) with hle | hle
      · obtain ⟨S, hS, hc⟩ := exists_won_card_le false t (by rwa [min_eq_left hle] at h)
        refine ⟨S, ?_, by rwa [min_eq_left hle]⟩
        simp only [List.map_cons, minimaxList, max_eq_true_iff, hS, true_or]
      · obtain ⟨S, hS, hc⟩ := existsList_won_card_le true ts (by rwa [min_eq_right hle] at h)
        refine ⟨S, ?_, by rwa [min_eq_right hle]⟩
        simp only [List.map_cons, minimaxList, max_eq_true_iff, hS, or_true]
  | false, t :: ts, h => by
      rw [proofNumberList] at h ⊢
      obtain ⟨S₁, h₁, c₁⟩ := exists_won_card_le true t (fun h' ↦ h (by simp [h']))
      obtain ⟨S₂, h₂, c₂⟩ := existsList_won_card_le false ts (fun h' ↦ h (by simp [h']))
      refine ⟨S₁ ∪ S₂, ?_, ?_⟩
      · simp only [List.map_cons, minimaxList, min_eq_true_iff]
        exact ⟨won_mono subset_union_left true t h₁, wonList_mono subset_union_right false ts h₂⟩
      · calc ((S₁ ∪ S₂).card : ℕ∞) ≤ (S₁.card + S₂.card : ℕ) := by
              exact_mod_cast card_union_le S₁ S₂
          _ ≤ _ := by push_cast; exact add_le_add c₁ c₂
end

/-- **In a finite game tree whose leaves carry pairwise distinct labels, the proof number
$\mathrm{pn}(t)$ is the least number of labels of a set that proves a win, and the disproof number
$\mathrm{dn}(t)$ the least number of labels of a set that proves a loss; a set reaching the number
exists when the number is finite.** Let $t$ be a finite game tree whose leaves carry labels, in
which the first player moves at the root when $p$ is true and the second player when $p$ is false,
the players alternating from one level to the next. Each leaf is won or lost for the first player; a
position of the first player is won when one of its children is won, and a position of the second
player is won when all its children are won, so that a position of the first player without children
is lost and a position of the second player without children is won. A set $S$ of labels proves a
win if the root is won for every assignment of values to the leaves in which the leaves with a label
in $S$ are won, and proves a loss if the root is lost for every assignment in which they are lost.
Assume that the labels of the leaves are pairwise distinct. Then:

1. every set that proves a win has at least $\mathrm{pn}(t)$ elements;
2. if $\mathrm{pn}(t)$ is finite, some set with exactly $\mathrm{pn}(t)$ elements proves a win;
3. every set that proves a loss has at least $\mathrm{dn}(t)$ elements;
4. if $\mathrm{dn}(t)$ is finite, some set with exactly $\mathrm{dn}(t)$ elements proves a loss.

Source: that the proof number is the least number of leaves that must be proved to prove the root,
and the disproof number the least number of leaves that must be disproved to disprove it, is the
meaning given to these numbers in L. V. Allis, M. van der Meulen and H. J. van den Herik,
*Proof-number search*, Artificial Intelligence 66 (1994) (not read; unverified). Derived here: the
proofs, for trees whose leaves carry pairwise distinct labels. -/
theorem proofNumber_eq_least (p : Bool) {t : GameTree ι}
    (ht : (leafValues t).Nodup) :
    (∀ S, ProvesWin p t S → proofNumber p t ≤ S.card) ∧
    (proofNumber p t ≠ ⊤ → ∃ S, ProvesWin p t S ∧ (S.card : ℕ∞) = proofNumber p t) ∧
    (∀ S, ProvesLoss p t S → disproofNumber p t ≤ S.card) ∧
    (disproofNumber p t ≠ ⊤ → ∃ S, ProvesLoss p t S ∧ (S.card : ℕ∞) = disproofNumber p t) := by
  classical
  -- The statement for proofs, for either player at the root.
  have hwin : ∀ q : Bool, (∀ S, ProvesWin q t S → proofNumber q t ≤ S.card) ∧
      (proofNumber q t ≠ ⊤ → ∃ S, ProvesWin q t S ∧ (S.card : ℕ∞) = proofNumber q t) := by
    intro q
    have low : ∀ S, ProvesWin q t S → proofNumber q t ≤ S.card := fun S hS ↦
      (proofNumber_le_countP S q t (provesWin_iff.1 hS)).trans
        (by exact_mod_cast countP_mem_le_card ht S)
    refine ⟨low, fun h ↦ ?_⟩
    obtain ⟨S, hS, hc⟩ := exists_won_card_le q t h
    exact ⟨S, provesWin_iff.2 hS, le_antisymm hc (low S (provesWin_iff.2 hS))⟩
  obtain ⟨h1, h2⟩ := hwin p
  obtain ⟨h3, h4⟩ := hwin (!p)
  refine ⟨h1, h2, fun S hS ↦ h3 S (provesLoss_iff.1 hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hc⟩ := h4 h
  exact ⟨S, provesLoss_iff.2 hS, hc⟩

/-- **In every finite game tree whose leaves carry labels, every set of labels that proves a win and
every set of labels that proves a loss have a common label.** Let $t$ be a finite game tree whose
leaves carry labels, in which the first player moves at the root when $p$ is true and the second
player when $p$ is false, the players alternating from one level to the next. Each leaf is won or
lost for the first player; a position of the first player is won when one of its children is won,
and a position of the second player is won when all its children are won, so that a position of the
first player without children is lost and a position of the second player without children is won. A
set $S$ of labels proves a win if the root is won for every assignment of values to the leaves in
which the leaves with a label in $S$ are won, and proves a loss if the root is lost for every
assignment in which they are lost. If $S$ proves a win and $D$ proves a loss, then $S$ and $D$ have
a common element.

Source: derived here. -/
theorem nonempty_inter_of_provesWin_of_provesLoss [DecidableEq ι] {p : Bool} {t : GameTree ι}
    {S D : Finset ι} (hS : ProvesWin p t S) (hD : ProvesLoss p t D) : (S ∩ D).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hw := hS (ind S) fun i hi ↦ by simp [ind, hi]
  have hl := hD (ind S) fun i hi ↦ by
    have : i ∉ S := fun hs ↦ by simpa [h] using mem_inter.2 ⟨hs, hi⟩
    simp [ind, this]
  rw [hw] at hl
  exact Bool.noConfusion hl

/-! ### The descent -/

-- A child's proof number for the first player is at most the sum over the children.
private theorem proofNumber_le_list_false {c : GameTree ι} :
    ∀ {ts : List (GameTree ι)}, c ∈ ts → proofNumber true c ≤ proofNumberList false ts
  | [], h => absurd h List.not_mem_nil
  | t :: ts, h => by
      rw [proofNumberList]
      rcases List.mem_cons.1 h with rfl | h
      · exact le_self_add
      · exact (proofNumber_le_list_false h).trans le_add_self

-- The least proof number over the children is at most a child's.
private theorem list_true_le_proofNumber {c : GameTree ι} :
    ∀ {ts : List (GameTree ι)}, c ∈ ts → proofNumberList true ts ≤ proofNumber false c
  | [], h => absurd h List.not_mem_nil
  | t :: ts, h => by
      rw [proofNumberList]
      rcases List.mem_cons.1 h with rfl | h
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (list_true_le_proofNumber h)

-- A finite least proof number over the children is a child's.
private theorem exists_mem_proofNumber_eq :
    ∀ {ts : List (GameTree ι)}, proofNumberList true ts ≠ ⊤ →
      ∃ c ∈ ts, proofNumber false c = proofNumberList true ts
  | [], h => absurd rfl h
  | t :: ts, h => by
      rw [proofNumberList] at h ⊢
      rcases le_total (proofNumber false t) (proofNumberList true ts) with hle | hle
      · exact ⟨t, by simp, (min_eq_left hle).symm⟩
      · obtain ⟨c, hc, he⟩ := exists_mem_proofNumber_eq (by rwa [min_eq_right hle] at h)
        exact ⟨c, List.mem_cons_of_mem _ hc, by rw [he, min_eq_right hle]⟩

-- The descent does not depend on which player is called the first.
private theorem IsMostProving.not {p : Bool} {t : GameTree ι} {i : ι}
    (h : IsMostProving p t i) : IsMostProving (!p) t i := by
  induction h with
  | leaf p i => exact .leaf _ i
  | first hc hmin _ ih => exact .second hc hmin ih
  | second hc hmin _ ih => exact .first hc hmin ih

-- With finite numbers at the root, the descent reaches a leaf.
private theorem exists_isMostProving : ∀ (t : GameTree ι) (p : Bool), proofNumber p t ≠ ⊤ →
    disproofNumber p t ≠ ⊤ → ∃ i, IsMostProving p t i
  | .leaf i, p, _, _ => ⟨i, .leaf p i⟩
  | .node ts, p, hp, hd => by
      have key : proofNumber true (.node ts) ≠ ⊤ → disproofNumber true (.node ts) ≠ ⊤ →
          ∃ i, IsMostProving true (.node ts) i := by
        intro hp hd
        rw [proofNumber] at hp
        obtain ⟨c, hc, he⟩ := exists_mem_proofNumber_eq hp
        have hpc : proofNumber false c ≠ ⊤ := by rwa [he]
        have hdc : disproofNumber false c ≠ ⊤ := fun h' ↦ hd (by
          have h1 : proofNumber true c ≤ proofNumberList false ts := proofNumber_le_list_false hc
          simp only [disproofNumber, Bool.not_true, Bool.not_false, proofNumber] at h' ⊢
          exact top_le_iff.1 (h' ▸ h1))
        obtain ⟨i, hi⟩ := exists_isMostProving c false hpc hdc
        exact ⟨i, .first hc (by rw [he, proofNumber]) hi⟩
      cases p with
      | true => exact key hp hd
      | false =>
        obtain ⟨i, hi⟩ := key hd hp
        exact ⟨i, hi.not⟩
termination_by t => t
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp_wf
  omega

-- The positions of the second player along the descent: a set proving every child.
private theorem existsList_won_mem [DecidableEq ι] {c : GameTree ι} {Sc : Finset ι} {i : ι}
    (hSc : minimax true (c.map (ind Sc)) = true) (hi : i ∈ Sc)
    (hcard : (Sc.card : ℕ∞) ≤ proofNumber true c) :
    ∀ {ts : List (GameTree ι)}, c ∈ ts → proofNumberList false ts ≠ ⊤ →
      ∃ S : Finset ι, minimaxList false (ts.map (GameTree.map (ind S))) = true ∧ i ∈ S ∧
        (S.card : ℕ∞) ≤ proofNumberList false ts
  | [], h, _ => absurd h List.not_mem_nil
  | t :: ts, h, hfin => by
      rw [proofNumberList] at hfin ⊢
      have ht : proofNumber true t ≠ ⊤ := fun h' ↦ hfin (by simp [h'])
      have hts : proofNumberList false ts ≠ ⊤ := fun h' ↦ hfin (by simp [h'])
      rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨S₂, h₂, c₂⟩ := existsList_won_card_le false ts hts
        refine ⟨Sc ∪ S₂, ?_, mem_union_left _ hi, ?_⟩
        · simp only [List.map_cons, minimaxList, min_eq_true_iff]
          exact ⟨won_mono subset_union_left true _ hSc,
            wonList_mono subset_union_right false ts h₂⟩
        · calc ((Sc ∪ S₂).card : ℕ∞) ≤ (Sc.card + S₂.card : ℕ) := by
                exact_mod_cast card_union_le Sc S₂
            _ ≤ _ := by push_cast; exact add_le_add hcard c₂
      · obtain ⟨S₁, h₁, c₁⟩ := exists_won_card_le true t ht
        obtain ⟨S₂, h₂, hi₂, c₂⟩ := existsList_won_mem hSc hi hcard h hts
        refine ⟨S₁ ∪ S₂, ?_, mem_union_right _ hi₂, ?_⟩
        · simp only [List.map_cons, minimaxList, min_eq_true_iff]
          exact ⟨won_mono subset_union_left true t h₁,
            wonList_mono subset_union_right false ts h₂⟩
        · calc ((S₁ ∪ S₂).card : ℕ∞) ≤ (S₁.card + S₂.card : ℕ) := by
                exact_mod_cast card_union_le S₁ S₂
            _ ≤ _ := by push_cast; exact add_le_add c₁ c₂

-- The leaf reached by the descent lies in a set of at most `proofNumber p t` labels that proves a
-- win.
private theorem won_of_isMostProving [DecidableEq ι] {p : Bool} {t : GameTree ι} {i : ι}
    (h : IsMostProving p t i) (hp : proofNumber p t ≠ ⊤) (hd : disproofNumber p t ≠ ⊤) :
    ∃ S : Finset ι, minimax p (t.map (ind S)) = true ∧ i ∈ S ∧
      (S.card : ℕ∞) ≤ proofNumber p t := by
  induction h with
  | leaf p i =>
      exact ⟨{i}, by rw [minimax_map_leaf]; simp [ind], by simp, by simp [proofNumber]⟩
  | @first ts c i hc hmin _ ih =>
      have hpc : proofNumber false c ≠ ⊤ := by rwa [hmin]
      have hdc : disproofNumber false c ≠ ⊤ := fun h' ↦ hd (by
        have h1 : proofNumber true c ≤ proofNumberList false ts := proofNumber_le_list_false hc
        simp only [disproofNumber, Bool.not_true, Bool.not_false, proofNumber] at h' ⊢
        exact top_le_iff.1 (h' ▸ h1))
      obtain ⟨S, hS, hi, hc'⟩ := ih hpc hdc
      refine ⟨S, ?_, hi, hc'.trans hmin.le⟩
      rw [minimax_map_node]
      exact eq_true_of_le (minimax_false_le_minimaxList_true (List.mem_map_of_mem hc)) hS
  | @second ts c i hc hmin _ ih =>
      have hpc : proofNumber true c ≠ ⊤ := fun h' ↦ hp (by
        have h1 : proofNumber true c ≤ proofNumberList false ts := proofNumber_le_list_false hc
        rw [proofNumber]
        exact top_le_iff.1 (h' ▸ h1))
      have hdc : disproofNumber true c ≠ ⊤ := by rwa [hmin]
      obtain ⟨Sc, hSc, hi, hcard⟩ := ih hpc hdc
      have hfin : proofNumberList false ts ≠ ⊤ := by rwa [proofNumber] at hp
      obtain ⟨S, hS, hiS, hc'⟩ := existsList_won_mem hSc hi hcard hc hfin
      exact ⟨S, by rw [minimax_map_node]; exact hS, hiS, by rw [proofNumber]; exact hc'⟩

/-- **In a finite game tree whose leaves carry pairwise distinct labels and whose proof and disproof
numbers are finite, the descent reaches a leaf, and every leaf it reaches lies in a smallest set
that proves a win and in a smallest set that proves a loss; among the sets that prove a win and
contain its label the least number of other labels is $\mathrm{pn}(t) - 1$, and among those that
prove a loss and contain it, $\mathrm{dn}(t) - 1$.** Let $t$ be a finite game tree whose leaves
carry labels, in which the first player moves at the root when $p$ is true and the second player
when $p$ is false, the players alternating from one level to the next. Each leaf is won or lost for
the first player; a position of the first player is won when one of its children is won, and a
position of the second player is won when all its children are won, so that a position of the first
player without children is lost and a position of the second player without children is won. A set
$S$ of labels proves a win if the root is won for every assignment of values to the leaves in which
the leaves with a label in $S$ are won, and proves a loss if the root is lost for every assignment
in which they are lost. Assume that the labels of the leaves are pairwise distinct and that the
proof number $\mathrm{pn}(t)$ and the disproof number $\mathrm{dn}(t)$ are finite. Then some label
is reached by the descent, and for every label $i$ reached by the descent, whatever the choices
among children with equal least numbers:

1. some set with $\mathrm{pn}(t)$ elements that contains $i$ proves a win;
2. some set with $\mathrm{dn}(t)$ elements that contains $i$ proves a loss;
3. every set $T$ such that $T \cup \{i\}$ proves a win has at least $\mathrm{pn}(t) - 1$ elements,
   and some set $T$ not containing $i$, with exactly $\mathrm{pn}(t) - 1$ elements, is such that
   $T \cup \{i\}$ proves a win;
4. every set $T$ such that $T \cup \{i\}$ proves a loss has at least $\mathrm{dn}(t) - 1$ elements,
   and some set $T$ not containing $i$, with exactly $\mathrm{dn}(t) - 1$ elements, is such that
   $T \cup \{i\}$ proves a loss.

Source: that a most-proving node lies in a smallest set that proves a win and in a smallest set that
proves a loss is shown in L. V. Allis, M. van der Meulen and H. J. van den Herik, *Proof-number
search*, Artificial Intelligence 66 (1994) (not read; unverified). Derived here: items 3 and 4, with
their proofs. -/
theorem isMostProving_mem_least [DecidableEq ι] {p : Bool} {t : GameTree ι}
    (ht : (leafValues t).Nodup) (hp : proofNumber p t ≠ ⊤) (hd : disproofNumber p t ≠ ⊤) :
    (∃ i, IsMostProving p t i) ∧
    ∀ i, IsMostProving p t i →
      (∃ S, ProvesWin p t S ∧ i ∈ S ∧ (S.card : ℕ∞) = proofNumber p t) ∧
      (∃ D, ProvesLoss p t D ∧ i ∈ D ∧ (D.card : ℕ∞) = disproofNumber p t) ∧
      (∀ T, ProvesWin p t (insert i T) → proofNumber p t ≤ T.card + 1) ∧
      (∃ T, i ∉ T ∧ ProvesWin p t (insert i T) ∧ (T.card : ℕ∞) + 1 = proofNumber p t) ∧
      (∀ T, ProvesLoss p t (insert i T) → disproofNumber p t ≤ T.card + 1) ∧
      (∃ T, i ∉ T ∧ ProvesLoss p t (insert i T) ∧ (T.card : ℕ∞) + 1 = disproofNumber p t) := by
  refine ⟨exists_isMostProving t p hp hd, fun i hi ↦ ?_⟩
  obtain ⟨low1, -, low2, -⟩ := proofNumber_eq_least p ht
  have win : ∀ q, IsMostProving q t i → proofNumber q t ≠ ⊤ → disproofNumber q t ≠ ⊤ →
      ∃ S, ProvesWin q t S ∧ i ∈ S ∧ (S.card : ℕ∞) = proofNumber q t := by
    intro q hq hpq hdq
    obtain ⟨S, hS, hiS, hc⟩ := won_of_isMostProving hq hpq hdq
    exact ⟨S, provesWin_iff.2 hS, hiS,
      le_antisymm hc ((proofNumber_eq_least q ht).1 S (provesWin_iff.2 hS))⟩
  obtain ⟨S, hS, hiS, hcS⟩ := win p hi hp hd
  obtain ⟨D, hD, hiD, hcD⟩ := win (!p) hi.not hd (by simpa [disproofNumber] using hp)
  have hcD' : (D.card : ℕ∞) = disproofNumber p t := hcD
  refine ⟨⟨S, hS, hiS, hcS⟩, ⟨D, provesLoss_iff.2 hD, hiD, hcD'⟩, fun T hT ↦ ?_,
    ⟨S.erase i, notMem_erase i S, by rwa [insert_erase hiS], ?_⟩, fun T hT ↦ ?_,
    ⟨D.erase i, notMem_erase i D, by rw [insert_erase hiD]; exact provesLoss_iff.2 hD, ?_⟩⟩
  · exact (low1 _ hT).trans (by exact_mod_cast card_insert_le i T)
  · rw [← hcS]; exact_mod_cast card_erase_add_one hiS
  · exact (low2 _ hT).trans (by exact_mod_cast card_insert_le i T)
  · rw [← hcD']; exact_mod_cast card_erase_add_one hiD

-- The least of equal proof numbers of a nonempty list of children.
private theorem list_min_const {a : ℕ∞} :
    ∀ {ts : List (GameTree ι)}, (∀ c ∈ ts, proofNumber false c = a) → ts ≠ [] →
      proofNumberList true ts = a
  | [], _, h => absurd rfl h
  | [t], h, _ => by simp [proofNumberList, h t (by simp)]
  | t :: u :: ts, h, _ => by
      rw [proofNumberList, h t (by simp),
        list_min_const (ts := u :: ts) (fun c hc ↦ h c (List.mem_cons_of_mem _ hc)) (by simp),
        min_self]

-- The sum of equal proof numbers of a list of children.
private theorem list_sum_const {b : ℕ∞} :
    ∀ {ts : List (GameTree ι)}, (∀ c ∈ ts, proofNumber true c = b) →
      proofNumberList false ts = ts.length * b
  | [], _ => by simp [proofNumberList]
  | t :: ts, h => by
      rw [proofNumberList, h t (by simp),
        list_sum_const (fun c hc ↦ h c (List.mem_cons_of_mem _ hc)), List.length_cons]
      push_cast
      ring

/-- **In a finite game tree with $k \ge 1$ children at every inner position and all leaves at depth
$H$, the proof and disproof numbers are $k^{\lfloor H/2 \rfloor}$ and $k^{\lceil H/2 \rceil}$ when
the first player moves at the root, and $k^{\lceil H/2 \rceil}$ and $k^{\lfloor H/2 \rfloor}$ when
the second player does.** Let $k \ge 1$ and $H \ge 0$ be integers, and let $t$ be a finite game tree
whose leaves carry labels, in which every inner position has exactly $k$ children and every leaf is
at depth $H$; the players alternate from one level to the next. Then:

1. with the first player at the root, $\mathrm{pn}(t) = k^{\lfloor H/2 \rfloor}$ and
   $\mathrm{dn}(t) = k^{\lceil H/2 \rceil}$;
2. with the second player at the root, $\mathrm{pn}(t) = k^{\lceil H/2 \rceil}$ and
   $\mathrm{dn}(t) = k^{\lfloor H/2 \rfloor}$.

When the labels of the leaves are pairwise distinct, these numbers are also the least numbers of
labels of sets that prove a win and a loss.

Source: derived here. For $H$ alternating binary layers, Sanjeev Arora and Boaz Barak,
*Computational Complexity: A Modern Approach*, 8 January 2007 web draft, Example 11.10, pp. 213–214,
<https://theory.cs.princeton.edu/complexity/book.pdf> (not read; unverified) states the worst-input
certificate bound $2^{\lceil H/2 \rceil}$. For minimax values, Knuth and Moore, *An analysis of
alpha-beta pruning*, Artificial Intelligence 6 (1975) (not read; unverified) give the lower bound
$k^{\lceil H/2 \rceil} + k^{\lfloor H/2 \rfloor} - 1$ on the leaves examined by every algorithm that
computes the minimax value of a uniform tree of branching factor $k$ and depth $H$ with distinct
leaf labels, on each input whose minimax value lies strictly between the least and the greatest
value; this bound does not apply to leaves that are only won or lost. -/
theorem proofNumber_uniform {k d : ℕ} (hk : 0 < k) {t : GameTree ι} (ht : Uniform k d t) :
    proofNumber true t = cutLeaves k d ∧ proofNumber false t = allLeaves k d ∧
      disproofNumber true t = allLeaves k d ∧ disproofNumber false t = cutLeaves k d := by
  suffices h : proofNumber true t = cutLeaves k d ∧ proofNumber false t = allLeaves k d by
    simp only [disproofNumber, Bool.not_true, Bool.not_false]
    exact ⟨h.1, h.2, h.2, h.1⟩
  induction ht with
  | leaf x => simp [proofNumber, cutLeaves_zero, allLeaves_zero]
  | @node d ts hlen hts ih =>
      have hne : ts ≠ [] := fun h' ↦ by simp [h'] at hlen; omega
      refine ⟨?_, ?_⟩
      · rw [proofNumber, cutLeaves_succ]
        exact list_min_const (fun c hc ↦ (ih c hc).2) hne
      · rw [proofNumber, allLeaves_succ, list_sum_const (fun c hc ↦ (ih c hc).1), hlen]
        push_cast
        rfl

end Cslib.Algorithms.Lean.ProofNumbers
