/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-! # Pooling electorates by maximum pairwise agreement -/

@[expose] public section
namespace MathlibExt.GameTheory.KemenyTopPooling

/-- **Pairwise agreements between an order and a ballot.** For each of the four names,
count the named candidates below it in both lists. On permutations of the four names
this counts each agreeing unordered pair once, so maximizing the weighted sum of these
counts is the Kemeny rule. Multiplicities count whole voters, not just distinct rankings.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.5, p. 231, asks about consistency
when electorates are pooled. The agreement tally used here is defined here. -/
def agree (s b : List (Fin 4)) :=
  let names : List (Fin 4) := [0, 1, 2, 3]
  (names.map fun i => (names.filter fun j =>
    decide (s.idxOf i<s.idxOf j ∧ b.idxOf i<b.idxOf j)).length).sum

/-- **Agreement on the top name alone does not survive Kemeny pooling.** The first bloc
has ballots $0312,3021,1230$ with weights $5,1,1$. The second has $2301,0123,1302$
with weights $5,5,4$. Take $x,y$ copies, nonnegative integers not both zero. The only
optimal orders are $0312$ for $4y≤3x$, $3012$ for $3x≤4y$ and $6y≤7x$, and $0123$ for
$7x≤6y$. At a shared endpoint both listed orders are optimal. Each unmixed bloc has a
unique order topped by zero; inside the strict middle window the unique winner is
three. This does not contradict consistency when both blocs agree on a whole order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.5, p. 231, concerns pooling.
The mixture window and ties under maximum pairwise agreement are proved here. -/
theorem switch (x y : ℕ) (live : 0 < x + y) :
    let L : List (Fin 4) := [0, 1, 2, 3]; let A : List (Fin 4) := [0, 3, 1, 2]
    let B : List (Fin 4) := [3, 0, 1, 2]; let C := L
    let a := fun s => 5 * agree s A + agree s [3, 0, 2, 1]+agree s [1, 2, 3, 0]
    let b := fun s => 5 * agree s [2, 3, 0, 1]+5 * agree s C + 4 * agree s [1, 3, 0, 2]
    let val := fun s => x * a s + y * b s
    ∀ s, (s ∈ L.permutations' ∧ ∀ r ∈ L.permutations', val r ≤ val s) ↔
      (s=A ∧ 4 * y ≤ 3 * x) ∨ (s=B ∧ 3 * x ≤ 4 * y ∧ 6 * y ≤ 7 * x) ∨ (s=C ∧ 7 * x ≤ 6 * y) := by
  intro L A B C a b val
  have cert : (∀ r ∈ L.permutations', r ∉ [A, B, C] →
      (∃ z ∈ [A, B, C], a r<a z ∧ b r ≤ b z) ∧ b r<b C) ∧
      (∀ r ∈ [A, B, C], r ∈ L.permutations') ∧
      a A=35 ∧ b A=42 ∧ a B=32 ∧ b B=46 ∧ a C=25 ∧ b C=52 := by
    dsimp only [L, A, B, C, a, b]; decide +kernel
  obtain ⟨prune, legal, aA, bA, aB, bB, aC, bC⟩ := cert
  have drop r (h : r ∈ L.permutations') (other : r ∉ [A, B, C]) :
      ∃ z ∈ [A, B, C], val r<val z := by
    obtain ⟨⟨z, mem, up, weak⟩, last⟩ := prune _ h other
    by_cases zero : x=0
    · refine ⟨C, by simp, ?_⟩
      simpa [val, zero] using Nat.mul_lt_mul_of_pos_left last (by omega : 0<y)
    · refine ⟨z, mem, ?_⟩; exact Nat.add_lt_add_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left up (by omega)) (Nat.mul_le_mul_left y weak)
  have simple s : (s ∈ L.permutations' ∧ ∀ r ∈ L.permutations', val r ≤ val s) ↔
      s ∈ [A, B, C] ∧ ∀ r ∈ [A, B, C], val r ≤ val s := by
    constructor
    · rintro ⟨ok, mx⟩; refine ⟨?_, fun r h => mx r (legal _ h)⟩
      by_contra ne; obtain ⟨z, mem, gt⟩ := drop s ok ne; exact gt.not_ge (mx z (legal _ mem))
    · rintro ⟨ok, mx⟩; refine ⟨legal _ ok, ?_⟩; intro r hr
      by_cases mem : r ∈ [A, B, C]
      · exact mx _ mem
      · obtain ⟨z, h, gt⟩ := drop r hr mem; exact gt.le.trans (mx _ h)
  have ab : A≠B := by decide
  have ac : A≠C := by decide
  have bc : B≠C := by decide
  intro s; rw [simple]; simp only [List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, val, aA, bA, aB, bB, aC, bC]
  rcases eq_or_ne s A with rfl|nA
  · simp [ab, ac, aA, bA]; omega
  rcases eq_or_ne s B with rfl|nB
  · simp [nA, bc, aB, bB]; omega
  rcases eq_or_ne s C with rfl|nC
  · simp [nA, nB, aC, bC]; omega
  · simp [nA, nB, nC]

end MathlibExt.GameTheory.KemenyTopPooling
