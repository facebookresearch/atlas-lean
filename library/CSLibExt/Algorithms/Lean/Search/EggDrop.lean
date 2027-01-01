/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# The largest building that a given number of eggs and drops can search in the egg-drop puzzle

A building has $n$ floors, and an egg dropped from the floor $f$ breaks exactly when $f \ge \theta$,
for a hidden lowest floor $\theta$; $\theta = n + 1$ means that no floor breaks it. With $k$ eggs
and at most $d$ drops, a strategy drops eggs one at a time, each choice based on the results so far,
loses each egg that breaks, and must name $\theta$. Strategies are decision trees. A strategy that
names $\theta$ for every $\theta \in \{1, \dots, n + 1\}$ exists exactly when
$n \le \binom d1 + \binom d2 + \dots + \binom dk$, for all natural numbers $k$, $d$ and $n$.

* `DecisionTree`, `DecisionTree.result`, `DecisionTree.Valid`: the strategies, their answer for
  each $\theta$, and the condition that every drop needs an egg and a drop left.
* `exists_decisionTree_iff`: some valid strategy names $\theta$ for every
  $\theta \in \{1, \dots, n + 1\}$ exactly when $n \le \sum_{i=1}^{k} \binom di$.

**Reading.** Two eggs need $14$ drops for $100$ floors, since
$\binom{13}1 + \binom{13}2 = 91 < 100 \le 105 = \binom{14}1 + \binom{14}2$, and three eggs need $9$,
since $92 < 100 \le 129$ (tests).

## References

* J. D. E. Konhauser, D. Velleman and S. Wagon, *Which Way Did the Bicycle Go? And Other Intriguing
  Mathematical Mysteries*, Mathematical Association of America (1996).
* M. Boardman, *The egg-drop numbers*, Mathematics Magazine 77 (2004), 368–372.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.EggDrop

/-- **A strategy for the egg-drop puzzle, as a decision tree.** A tree is either an answer $a$,
which names the floor $a$ as the lowest floor from which an egg breaks, or a drop of an egg from the
floor $f$, followed by one tree if the egg breaks and by another tree if it does not.

Source: in substance, the strategies of the egg-drop puzzle of J. D. E. Konhauser, D. Velleman and
S. Wagon, *Which Way Did the Bicycle Go? And Other Intriguing Mathematical Mysteries*, Mathematical
Association of America (1996). -/
inductive DecisionTree : Type
  | answer (a : ℕ) : DecisionTree
  | drop (f : ℕ) (broken survived : DecisionTree) : DecisionTree

namespace DecisionTree

/-- **The answer of a tree when the lowest floor from which an egg breaks is $\theta$: an egg
dropped from the floor $f$ breaks exactly when $f \ge \theta$.** For a natural number $\theta$,
follow the tree: at a drop from the floor $f$, go to the branch of a broken egg when $f \ge \theta$
and to the other branch otherwise; the result is the floor named by the answer reached. For a
building of $n$ floors, $\theta = n + 1$ means that an egg breaks from no floor of the building.

Source: in substance, the puzzle of J. D. E. Konhauser, D. Velleman and S. Wagon, *Which Way Did the
Bicycle Go? And Other Intriguing Mathematical Mysteries*, Mathematical Association of America
(1996). -/
def result : DecisionTree → ℕ → ℕ
  | answer a, _ => a
  | drop f s₁ s₂, θ => if θ ≤ f then result s₁ θ else result s₂ θ

/-- **A tree that respects the eggs and the drops: every drop needs an egg and a drop left.** For
natural numbers $k$ and $d$, an answer is valid with $k$ eggs and $d$ drops. A drop is valid when
$k \ge 1$ and $d \ge 1$, its branch for a broken egg is valid with $k - 1$ eggs and $d - 1$ drops,
and its other branch is valid with $k$ eggs and $d - 1$ drops: a broken egg is lost, a surviving egg
can be dropped again, and each drop uses one of the $d$ drops. The condition is asked of every
branch.

Source: in substance, the puzzle of J. D. E. Konhauser, D. Velleman and S. Wagon, *Which Way Did the
Bicycle Go? And Other Intriguing Mathematical Mysteries*, Mathematical Association of America
(1996). -/
def Valid : DecisionTree → ℕ → ℕ → Prop
  | answer _, _, _ => True
  | drop _ s₁ s₂, k, d => 1 ≤ k ∧ 1 ≤ d ∧ Valid s₁ (k - 1) (d - 1) ∧ Valid s₂ k (d - 1)

end DecisionTree

open DecisionTree Finset

-- The largest building for `k` eggs and `d` drops.
private def floors (d k : ℕ) : ℕ := ∑ i ∈ Icc 1 k, d.choose i

-- No egg, no floor.
private lemma floors_zero_right (d : ℕ) : floors d 0 = 0 := by simp [floors]

-- One more egg adds `C(d, k + 1)` floors.
private lemma floors_succ_right (d k : ℕ) : floors d (k + 1) = floors d k + d.choose (k + 1) := by
  unfold floors
  rw [sum_Icc_succ_top (by omega)]

-- No drop, no floor.
private lemma floors_zero_left (k : ℕ) : floors 0 k = 0 := by
  unfold floors
  exact sum_eq_zero fun i hi => Nat.choose_eq_zero_of_lt (by simp at hi; omega)

-- Pascal's rule for the largest buildings.
private lemma floors_succ_succ (d k : ℕ) :
    floors (d + 1) (k + 1) = floors d k + 1 + floors d (k + 1) := by
  induction k with
  | zero => simp [floors_succ_right, floors_zero_right]; ring
  | succ k ih =>
    rw [floors_succ_right, ih, floors_succ_right d (k + 1), floors_succ_right d k,
      Nat.choose_succ_succ]
    ring

-- A correct tree on an interval of `m + 1` thresholds needs `m ≤ floors d k`.
private lemma le_floors (s : DecisionTree) :
    ∀ k d a m, s.Valid k d → (∀ θ ∈ Icc a (a + m), s.result θ = θ) → m ≤ floors d k := by
  induction s with
  | answer b =>
    intro k d a m _ h
    have h1 := h a (by simp)
    have h2 := h (a + m) (by simp)
    simp only [result] at h1 h2
    omega
  | drop f s₁ s₂ ih₁ ih₂ =>
    intro k d a m hv h
    obtain ⟨hk, hd, hv₁, hv₂⟩ := hv
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hv₁ hv₂
    rw [floors_succ_succ]
    by_cases hfa : f < a
    · have := ih₂ (k' + 1) d' a m hv₂ fun θ hθ => by
        have := h θ hθ
        simp only [mem_Icc] at hθ
        simpa [result, show ¬ θ ≤ f by omega] using this
      omega
    by_cases hfm : a + m ≤ f
    · have := ih₁ k' d' a m hv₁ fun θ hθ => by
        have := h θ hθ
        simp only [mem_Icc] at hθ
        simpa [result, show θ ≤ f by omega] using this
      omega
    have h₁ := ih₁ k' d' a (f - a) hv₁ fun θ hθ => by
      simp only [mem_Icc] at hθ
      have := h θ (by simp only [mem_Icc]; omega)
      simpa [result, show θ ≤ f by omega] using this
    have h₂ := ih₂ (k' + 1) d' (f + 1) (a + m - (f + 1)) hv₂ fun θ hθ => by
      simp only [mem_Icc] at hθ
      have := h θ (by simp only [mem_Icc]; omega)
      simpa [result, show ¬ θ ≤ f by omega] using this
    omega

-- A correct tree on an interval of `m + 1` thresholds exists when `m ≤ floors d k`.
private lemma exists_tree (d : ℕ) :
    ∀ k a m, m ≤ floors d k → ∃ s : DecisionTree, s.Valid k d ∧
      ∀ θ ∈ Icc a (a + m), s.result θ = θ := by
  induction d with
  | zero =>
    intro k a m hm
    rw [floors_zero_left] at hm
    refine ⟨answer a, trivial, fun θ hθ => ?_⟩
    simp only [mem_Icc] at hθ
    simp only [result]
    omega
  | succ d ih =>
    intro k a m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · refine ⟨answer a, trivial, fun θ hθ => ?_⟩
      simp only [mem_Icc] at hθ
      simp only [result]
      omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      rcases k with _ | k'
      · rw [floors_zero_right] at hm; omega
      · exact ⟨k', rfl⟩
    rw [floors_succ_succ] at hm
    set j := min (m - 1) (floors d k')
    obtain ⟨s₁, hv₁, h₁⟩ := ih k' a j (min_le_right _ _)
    obtain ⟨s₂, hv₂, h₂⟩ := ih (k' + 1) (a + j + 1) (m - j - 1) (by omega)
    refine ⟨drop (a + j) s₁ s₂, ⟨by omega, by omega, by simpa using hv₁, by simpa using hv₂⟩,
      fun θ hθ => ?_⟩
    simp only [mem_Icc] at hθ
    simp only [result]
    split_ifs with hθj
    · exact h₁ θ (by simp only [mem_Icc]; omega)
    · exact h₂ θ (by simp only [mem_Icc]; omega)

/-- **For all natural numbers $k$, $d$ and $n$, some strategy with $k$ eggs and $d$ drops finds, in
a building of $n$ floors, the lowest floor from which an egg breaks, or that no floor breaks it,
exactly when $n \le \binom d1 + \dots + \binom dk$.** A strategy is a decision tree that drops eggs
from floors, where an egg dropped from the floor $f$ breaks exactly when $f \ge \theta$ for a
hidden $\theta \in \{1, \dots, n + 1\}$, the value $n + 1$ meaning that no floor of the building
breaks it. Some tree valid with $k$ eggs and $d$ drops has the result $\theta$ for every
$\theta \in \{1, \dots, n + 1\}$ if and only if $n \le \sum_{i=1}^{k} \binom di$. For $k = 0$ or
$d = 0$ the sum is $0$.

Source: in substance, M. Boardman, *The egg-drop numbers*, Mathematics Magazine 77 (2004), 368–372,
for the egg-drop puzzle of J. D. E. Konhauser, D. Velleman and S. Wagon, *Which Way Did the Bicycle
Go? And Other Intriguing Mathematical Mysteries*, Mathematical Association of America (1996).
Derived here: the statement for decision trees. -/
theorem exists_decisionTree_iff (k d n : ℕ) :
    (∃ s : DecisionTree, s.Valid k d ∧ ∀ θ ∈ Finset.Icc 1 (n + 1), s.result θ = θ) ↔
      n ≤ ∑ j ∈ Finset.Icc 1 k, d.choose j := by
  rw [show n + 1 = 1 + n by ring]
  constructor
  · rintro ⟨s, hv, h⟩
    exact le_floors s k d 1 n hv h
  · exact exists_tree d k 1 n

end Cslib.Algorithms.Lean.EggDrop
