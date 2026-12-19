/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.GreedyCompatibility
import Mathlib.Tactic

/-!
**Disjoint maximum ties and a genuine incident tie.**
Four roommates admit two disjoint pairs with the same best shared score. Reversing the input
order still yields the same two pairs. On a two-by-two board with all scores equal, changing
the tie order gives different weakly stable assignments instead.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercises 10.5 and 10.8, p. 189, motivate the two greedy
settings. The tied instances, outputs and nonuniqueness check are derived here. -/

namespace MathlibExtTest.GameTheory.Matching.GreedyCompatibility

open MathlibExt.GameTheory.Matching.GreedyCompatibility Finset

private abbrev Room := Finset (Fin 4)
private def rooms : List Room := [{0, 2}, {2, 3}, {1, 2}, {0, 3}, {1, 3}, {0, 1}]
private def points (e : Room) : ℕ :=
  if e = {0, 1} ∨ e = {2, 3} then 20 else ∑ i ∈ e, 2 ^ i.val

example : greedy overlap (fun _ => Or.inl rfl) points rooms = {{0, 1}, {2, 3}} ∧
    greedy overlap (fun _ => Or.inl rfl) points rooms.reverse = {{0, 1}, {2, 3}} := by
  decide +kernel

example : let l : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
    let r : List (Bool × Bool) := [(false, true), (false, false), (true, true), (true, false)]
    let w := fun _ : Bool × Bool => (1 : ℕ)
    let a := greedy shareEnd (fun _ => Or.inl rfl) w l
    let b := greedy shareEnd (fun _ => Or.inl rfl) w r
    a ≠ b ∧ Stable shareEnd w univ a ∧ Stable shareEnd w univ b := by
  intro l r w a b
  have H (xs : List (Bool × Bool)) := (greedy_correct (T := shareEnd) (w := w)
    (fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm))
    (greedy_run (T := shareEnd) (w := w) (fun _ => Or.inl rfl) xs)).1
  refine ⟨by decide +kernel, ?_, ?_⟩
  · simpa only [show l.toFinset = univ by decide] using H l
  · simpa only [show r.toFinset = univ by decide] using H r

end MathlibExtTest.GameTheory.Matching.GreedyCompatibility
