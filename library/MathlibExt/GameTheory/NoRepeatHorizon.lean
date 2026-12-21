/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.GameTheory.NoRepeat

variable {X : Type*} [DecidableEq X]

/-- **A legal continuation without repeated states.** A state records a board position and
whose turn it is. A proposed move must satisfy the game's move rule and reach a state not
in the visited set. The turn changes even when the board position stays the same. The list
records the successive board positions after the current one.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §1.2, Lemma 1.2.3, p. 21, for the state repetition
rule; dependence of allowable moves on the visited set is permitted here. -/
def Legal (move : Finset (X × Bool) → X × Bool → X → Prop) (seen : Finset (X × Bool))
    (s : X × Bool) : List X → Prop
  | [] => True
  | x :: xs => move seen s x ∧ (x, !s.2) ∉ seen ∧
    Legal move (insert (x, !s.2) seen) (x, !s.2) xs

/-- **Remaining horizon from a visited set.** With $n$ board positions there are $2n$ states
including the side to move. If $v$ states are already marked as visited, a legal continuation
contains at most $2n-v$ further moves.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §1.2, Lemma 1.2.3 and proof, p. 21, for progressive
boundedness by counting states; the bound from an arbitrary visited set is proved here. -/
theorem length_add_seen_le [Fintype X] (move : Finset (X × Bool) → X × Bool → X → Prop)
    {seen : Finset (X × Bool)} {s : X × Bool} {xs : List X} (h : Legal move seen s xs) :
    xs.length + seen.card ≤ 2 * Fintype.card X := by
  induction xs generalizing seen s with
  | nil => simpa [Nat.mul_comm, Fintype.card_prod] using seen.card_le_univ
  | cons x xs ih =>
    obtain ⟨_, hfresh, htail⟩ := h
    have h := ih htail
    rw [Finset.card_insert_of_notMem hfresh] at h
    simpa only [List.length_cons, Nat.add_right_comm xs.length 1, Nat.add_assoc] using h

/-- **A longest legal continuation exists.** Starting with just the initial state visited,
there is a legal sequence which ends without a legal next move and is at least as long as
every legal sequence. Its length plus the initial state is bounded by $2n$ for $n$ possible
board positions. In particular, play cannot go on forever even if the underlying graph cycles.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, Definition 1.0.2, p. 12, and §1.2, Lemma 1.2.3, p. 21,
for progressive boundedness; attainment and the moves-versus-states count are proved here. -/
theorem exists_longest_play [Fintype X] (move : Finset (X × Bool) → X × Bool → X → Prop)
    (s : X × Bool) : ∃ xs : List X, Legal move {s} s xs ∧
      xs.length + 1 ≤ 2 * Fintype.card X ∧
      (∀ ys, Legal move {s} s ys → ys.length ≤ xs.length) ∧
      ∀ x : X, ¬ Legal move {s} s (xs ++ [x]) := by
  classical
  let lens := (Finset.range (2 * Fintype.card X + 1)).filter fun k =>
    ∃ ys, Legal move {s} s ys ∧ ys.length = k
  have mem {ys : List X} (hy : Legal move {s} s ys) : ys.length ∈ lens := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      have h := length_add_seen_le move hy
      simp only [Finset.card_singleton] at h; omega
    · exact ⟨ys, hy, rfl⟩
  have hne : lens.Nonempty := ⟨0, mem (ys := []) trivial⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image lens id hne
  obtain ⟨xs, hx, rfl⟩ := (Finset.mem_filter.mp hk).2
  have H (ys) (hy : Legal move {s} s ys) : ys.length ≤ xs.length := hmax _ (mem hy)
  refine ⟨xs, hx, by simpa using length_add_seen_le move hx, H, fun x h => ?_⟩
  simpa using H _ h

private theorem doubled_legal (l : List X) (hn : l.Nodup) (seen : Finset (X × Bool))
    (s : X × Bool) (fresh : ∀ x ∈ l, ∀ b, (x, b) ∉ seen) :
    Legal (fun _ _ _ => True) seen s (l.flatMap fun x => [x, x]) := by
  induction l generalizing seen s with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    change True ∧ (a, !s.2) ∉ seen ∧ True ∧ (a, !!s.2) ∉ insert (a, !s.2) seen ∧ _
    refine ⟨trivial, fresh a (by simp) _, trivial, ?_, ih hnd _ _ ?_⟩
    · simp only [Finset.mem_insert, Prod.mk.injEq, true_and, not_or]
      exact ⟨Bool.not_ne_self _, fresh a (by simp) _⟩
    · intro x hx b
      have ne : x ≠ a := fun eq => hnot (eq ▸ hx)
      simpa [ne] using fresh x (List.mem_cons_of_mem _ hx) b

/-- **Sharpness of the state-count bound.** When every move to a fresh state is allowed,
from every starting state a legal sequence of $2n-1$ moves visits all $2n$ position-turn
states, where $n$ is the number of board positions.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §1.2, Lemma 1.2.3, p. 21, for the upper bound;
attainment by the unrestricted move rule is proved here. -/
theorem exists_play_visiting_all [Fintype X] (s : X × Bool) : ∃ xs : List X,
    Legal (fun _ _ _ => True) {s} s xs ∧ xs.length + 1 = 2 * Fintype.card X := by
  obtain ⟨a,b⟩ := s
  let l := (Finset.univ.erase a).toList
  refine ⟨a :: l.flatMap (fun x => [x,x]), ⟨trivial, by simp, ?_⟩, ?_⟩
  · apply doubled_legal _ (Finset.nodup_toList _)
    intro x hx c
    have ne : x ≠ a := (Finset.mem_erase.mp (Finset.mem_toList.mp hx)).1
    simp [ne]
  · have pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨a⟩
    have card : l.length = Fintype.card X - 1 := by simp [l]
    have H (u : List X) : (u.flatMap fun x => [x,x]).length = 2 * u.length := by
      induction u with
      | nil => rfl
      | cons x u ih => simp [List.flatMap_cons, ih]; omega
    rw [List.length_cons, H, card]; omega

end MathlibExt.GameTheory.NoRepeat
