/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! # Distinguishing continuations for square differences -/

@[expose] public section
namespace SquareGap

/-- **The ordered binary block language with square difference.**
A word has an initial run of $m$ zeros followed by $m+k^2$ ones for natural $m,k$.
In particular a negative difference is not a square, and difference zero is permitted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
Exercise 3(m), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the block
language in the nonregularity exercise. -/
def language : Language Bool := {w | ∃ m k : Nat,
  w = List.replicate m false ++ List.replicate (m+k^2) true}

private theorem blocks (i j : Nat) : List.replicate i false ++ List.replicate j true ∈ language ↔
    ∃ k : Nat, j = i + k^2 := by
  constructor
  · rintro ⟨m,k,e⟩
    have h := congrArg (List.count false) e; have t := congrArg (List.count true) e
    simp [List.count_replicate] at h t; exact ⟨k,by omega⟩
  · rintro ⟨k,rfl⟩; exact ⟨i,k,rfl⟩

/-- **Explicit continuation separating any two unequal zero-prefix lengths.**
When $i<j$, append $j+(j-i)^2$ ones. The difference for the longer prefix is a square;
for the shorter prefix it is strictly between that square and the next one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
Exercise 3(m), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This constructs
witnesses for the exercise rather than invoking a unary restriction. -/
theorem distinguish {i j : Nat} (h : i < j) :
    let suffix := List.replicate (j + (j-i)^2) true
    List.replicate j false ++ suffix ∈ language ∧ List.replicate i false ++ suffix ∉ language := by
  intro suffix; dsimp only [suffix]; rw [blocks,blocks]; refine ⟨⟨j-i,rfl⟩,?_⟩
  rintro ⟨k,hk⟩; let d := j-i
  have eq : j = i+d := by dsimp [d]; omega
  change j+d^2 = i+k^2 at hk
  by_cases small : k ≤ d
  · have le := Nat.pow_le_pow_left small 2; omega
  · have le := Nat.pow_le_pow_left (show d+1 ≤ k by omega) 2; nlinarith

/-- **No finite deterministic automaton recognizes square-gap blocks.**
The infinitely many zero-only prefixes must reach pairwise distinct states in any DFA
recognizing the language, since each pair has a common continuation with opposite outcomes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
Exercise 3(m), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
requests nonregularity; the injection into the state set is proved here. -/
theorem not_regular : ¬language.IsRegular := by
  rintro ⟨Q,_,M,hM⟩
  let state := fun i => M.eval (List.replicate i false)
  have sep {i j : Nat} (h : i < j) : state i ≠ state j := by
    intro e; let z := List.replicate (j + (j-i)^2) true
    obtain ⟨yes,no⟩ := distinguish h
    have same : ∀ k, List.replicate k false ++ z ∈ language ↔
        M.evalFrom (state k) z ∈ M.accept := by
      intro k
      rw [←hM,DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append]; rfl
    exact no ((same i).2 (e ▸ (same j).1 yes))
  have inj : Function.Injective state := by
    intro i j same; rcases lt_trichotomy i j with h|h|h
    · exact (sep h same).elim
    · exact h
    · exact (sep h same.symm).elim
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite state
  exact ne (inj e)

end SquareGap
