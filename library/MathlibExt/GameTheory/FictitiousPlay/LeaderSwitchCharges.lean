/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FictitiousPlay.RobinsonPlay
import Mathlib.Tactic

/-! # Tracking the finite-time fictitious-play gap by switches -/

@[expose] public section
namespace MathlibExt.GameTheory.FictitiousPlay.LeaderSwitchCharges

open Finset

/-- **Exact one-round change in the cumulative security gap.** In simultaneous zero-sum
fictitious play, let row maximize its cumulative scores and column minimize its scores,
with arbitrary choices at ties. The gap is the maximum row score minus the minimum column
score, without dividing by elapsed time. Its increase in one round is the sum of the two
new-score advantages of the new leaders over the old leaders. Each advantage is nonnegative;
the gap stays unchanged exactly when both old leaders remain optimal at the new scores.
Initial scores may include offsets. No convergence hypothesis is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 18 Notes, p. 330, describes the empirical
best-response dynamics. The finite-horizon change identity and equality test are derived here. -/
theorem increment {I J : Type*} {A : Matrix I J ℝ} {U : ℕ → J → ℝ} {V : ℕ → I → ℝ}
    {r : ℕ → I} {c : ℕ → J} {H : ℕ} (play : IsRobinsonPlayUpTo A U V r c H) (t : ℕ) (ht : t < H) :
    let G := fun s => V s (r s) - U s (c s)
    let row := V (t + 1) (r (t + 1)) - V (t + 1) (r t)
    let col := U (t + 1) (c t) - U (t + 1) (c (t + 1))
    G (t + 1) - G t = row + col ∧ 0 ≤ row ∧ 0 ≤ col ∧ (G (t + 1)=G t ↔ row=0 ∧ col=0) := by
  intro G row col
  have e : G (t + 1) - G t = row + col := by
    dsimp [G, row, col]; rw [play.V_succ t ht (r t), play.U_succ t ht (c t)]; ring
  have a : 0 ≤ row := sub_nonneg.mpr (play.row_best (t + 1) ht (r t))
  have b : 0 ≤ col := sub_nonneg.mpr (play.col_best (t + 1) ht (c t))
  refine ⟨e, a, b,⟨?_, ?_⟩⟩
  · intro tie; constructor <;> linarith
  · rintro ⟨x, y⟩; linarith

/-- **Gap growth over a finite horizon is bounded by the rounds with a change of action.**
Suppose every payoff
entry lies in $[l,h]$. From time zero through $T$, the cumulative security gap grows by the
sum of the two nonnegative leader advantages on each completed round. Its growth is at most
$h-l$ times the number of rounds on which either selected action changes. A simultaneous
switch by both players is counted only once. The bound is only an upper bound; it does not
assert that every change of action has a positive charge.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 18 Notes, p. 330, describes fictitious
play in zero-sum games. The switch-sensitive ledger and bound are proved here. -/
theorem horizon {I J : Type*} [DecidableEq I] [DecidableEq J] {A : Matrix I J ℝ}
    {U : ℕ → J → ℝ} {V : ℕ → I → ℝ} {r : ℕ → I} {c : ℕ → J} {H : ℕ}
    (play : IsRobinsonPlayUpTo A U V r c H) (l h : ℝ) (box : ∀ i j, A i j ∈ Set.Icc l h)
    (T : ℕ) (time : T ≤ H) : let G := fun s => V s (r s) - U s (c s)
    let changed := fun t => r (t + 1) ≠ r t ∨ c (t + 1) ≠ c t
    let charge := fun t =>
      V (t + 1) (r (t + 1)) - V (t + 1) (r t) + (U (t + 1) (c t) - U (t + 1) (c (t + 1)))
    G T - G 0 = (∑ t ∈ range T, charge t) ∧ 0 ≤ G T - G 0 ∧
      G T - G 0 ≤ ((range T).filter changed).card * (h - l) := by
  intro G changed charge
  have step (t : ℕ) (ht : t < H) : G (t + 1) - G t = charge t := (increment play t ht).1
  have eq : G T - G 0 = ∑ t ∈ range T, charge t := by
    induction T with
    | zero => simp
    | succ t ih => rw [sum_range_succ,← step t (by omega),← ih (by omega)]; ring
  rw [eq]; refine ⟨rfl, ?_, ?_⟩
  · apply sum_nonneg; intro t ht; have a := increment play t (lt_of_lt_of_le (mem_range.mp ht) time)
    exact add_nonneg a.2.1 a.2.2.1
  · have upper (t : ℕ) (use : t ∈ range T) : charge t ≤ if changed t then h - l else 0 := by
      have ht := lt_of_lt_of_le (mem_range.mp use) time
      by_cases active : changed t
      · rw [ite_eq_left active,← step t ht]; dsimp [G]
        rw [play.V_succ t ht, play.U_succ t ht]
        linarith [play.row_best t ht.le (r (t + 1)), play.col_best t ht.le (c (t + 1)),
          (box (r (t + 1)) (c t)).2, (box (r t) (c (t + 1))).1]
      · have same : r (t + 1)=r t ∧ c (t + 1)=c t := by simpa [changed] using active
        simp [charge, active, same.1, same.2]
    have bound := sum_le_sum upper; rw [← sum_filter, sum_const, nsmul_eq_mul] at bound; exact bound

end MathlibExt.GameTheory.FictitiousPlay.LeaderSwitchCharges
