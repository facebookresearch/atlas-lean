/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Straight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Steps of closed grid walks

The steps of a list of grid points, open or closed up, and the telescoping sums along them.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- Steps of a list, without closing it. -/
def steps (l : List (ℕ × ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) := l.zip l.tail

/- Steps of the closed walk through `l`, the last point joined back to the first. -/
def csteps (l : List (ℕ × ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) := steps (l ++ l.take 1)

/- Telescoping along a list. -/
theorem steps_telescope (f : ℕ × ℕ → ℤ) : ∀ (y : ℕ × ℕ) (r : List (ℕ × ℕ)),
    ((steps (y :: r)).map fun e => f e.2 - f e.1).sum = f ((y :: r).getLastD y) - f y
  | y, [] => by simp [steps]
  | y, z :: r => by
    have := steps_telescope f z r
    simp only [steps, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
    rw [this]
    simp only [List.getLastD_cons]
    ring

/- Telescoping around a closed walk. -/
theorem csteps_telescope (f : ℕ × ℕ → ℤ) : ∀ l : List (ℕ × ℕ),
    ((csteps l).map fun e => f e.2 - f e.1).sum = 0
  | [] => rfl
  | x :: rest => by
    unfold csteps
    rw [List.take_one, List.head?_cons, Option.toList_some, List.cons_append,
      steps_telescope, ← List.cons_append, List.getLastD_eq_getLast?, List.getLast?_concat]
    simp

theorem mem_csteps {l : List (ℕ × ℕ)} {e : (ℕ × ℕ) × (ℕ × ℕ)} (h : e ∈ csteps l) :
    e.1 ∈ l ∧ e.2 ∈ l := by
  have sub : ∀ r ∈ l ++ l.take 1, r ∈ l := by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact h
    · exact List.mem_of_mem_take h
  unfold csteps steps at h
  exact ⟨sub _ (List.of_mem_zip h).1, sub _ (List.mem_of_mem_tail (List.of_mem_zip h).2)⟩

theorem steps_append : ∀ (A : List (ℕ × ℕ)) (a b : ℕ × ℕ) (B : List (ℕ × ℕ)),
    steps (A ++ [a] ++ b :: B) = steps (A ++ [a]) ++ (a, b) :: steps (b :: B)
  | [], a, b, B => by simp [steps]
  | [z], a, b, B => by simp [steps]
  | z :: z' :: A, a, b, B => by
    have := steps_append (z' :: A) a b B
    simp only [steps, List.cons_append, List.tail_cons, List.zip_cons_cons] at this ⊢
    rw [this]

theorem forall_steps_of_isChain {R : ℕ × ℕ → ℕ × ℕ → Prop} :
    ∀ {l : List (ℕ × ℕ)}, l.IsChain R → ∀ e ∈ steps l, R e.1 e.2
  | [], _, e, he => by simp [steps] at he
  | [_], _, e, he => by simp [steps] at he
  | x :: y :: l, h, e, he => by
    obtain ⟨hxy, h'⟩ := List.isChain_cons_cons.mp h
    simp only [steps, List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hxy
    · exact forall_steps_of_isChain h' e he

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
