/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # What an aggregate route supply curve hides about an outage -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RouteOutageTwins
open Finset

/-- **Traffic supportable at a quoted travel cost.** Each route opens at its own
free-flow cost $a$ and fills at cost $b>a$. Its marginal travel cost rises by one per
unit of traffic between those points. At a quoted cost $p$ the supported traffic is
zero below the opening cost, the difference $p-a$ in between and the full capacity
$b-a$ above the filling cost. The aggregate reading sums these flows across routes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, concerns congestion
costs on roads. The capped traffic supply experiment is defined here. -/
def flow (a b p : ℝ) := min (b - a) (max 0 (p - a))

/-- **All aggregate readings can conceal an arbitrarily large outage-loss ratio.**
For every positive integer factor $k$, two networks with $2k+1$ indexed routes have
the same distinct nonnegative opening costs and the same multiset of filling costs.
All capacities in both are strictly positive. Nevertheless losing the largest route
in the second removes more than $k$ times the capacity lost with the largest route
in the first. The two networks agree in total supported traffic at *every* real cost,
not merely at peak traffic. In the first all capacities are two; in the second all
but the first are one. A closing removes its route's whole installed capacity.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, describes travelers'
route choices. The indistinguishable curves and different outage costs are established here. -/
theorem networks (k : ℕ) (positive : 0 < k) :
    let n := 2 * k
    ∃ a b B : ℕ → ℝ, (∀ i≤n, 0≤a i ∧ b i - a i=2 ∧ 0<B i - a i) ∧
      (∀ i j, i < j → j≤n → a i<a j) ∧ (∀ f : ℝ → ℝ,
        (∑ i ∈ range (n + 1), f (b i))=∑ i ∈ range (n + 1), f (B i)) ∧
      (∀ p : ℝ, (∑ i ∈ range (n + 1), flow (a i) (b i) p)=∑ i ∈ range (n + 1), flow (a i) (B i) p) ∧
      (∀ i, 0 < i → i≤n → B i - a i=1) ∧ 2 * (k : ℝ)<B 0 - a 0 ∧
      (∃ i, 0 < i ∧ i≤n ∧ B i - a i<B 0 - a 0) := by
  intro n; let a := fun i : ℕ => (i : ℝ); let b := fun i => a i + 2
  let B := fun i : ℕ => if i=0 then b n else a i + 1
  have next i : B (i + 1)=b i := by simp [B, b, a]; ring
  have sums (f : ℝ → ℝ) : (∑ i ∈ range (n + 1), f (b i))=∑ i ∈ range (n + 1), f (B i) := by
    rw [sum_range_succ, sum_range_succ' (fun i => f (B i))]; simp only [next]; simp [B]
  have cap i : a i≤B i := by
    dsimp [B, b, a]; split_ifs with e
    · subst i; simp only [Nat.cast_zero]; positivity
    · linarith
  have clipped u v p (ord : u≤v) : flow u v p=max 0 (p - u) - max 0 (p - v) := by
    dsimp [flow]; rcases le_or_gt p u with l|l
    · rw [max_eq_left (sub_nonpos.mpr l), max_eq_left (sub_nonpos.mpr (l.trans ord)),
        min_eq_right (sub_nonneg.mpr ord)]; ring
    · rw [max_eq_right (sub_nonneg.mpr l.le)]; rcases le_or_gt p v with h | h
      · rw [max_eq_left (sub_nonpos.mpr h), min_eq_right (by linarith)]; ring
      · rw [max_eq_right (sub_nonneg.mpr h.le), min_eq_left (by linarith)]; ring
  refine ⟨a, b, B, ?_, ?_, sums, ?_, ?_, ?_, ?_⟩
  · intro i _; refine ⟨Nat.cast_nonneg _, by dsimp [a, b]; ring, ?_⟩
    dsimp [a, b, B]; split_ifs with e
    · subst i; simp only [Nat.cast_zero, sub_zero]; positivity
    · linarith
  · intro i j ij _; dsimp [a]; exact_mod_cast ij
  · intro p; have eq1 i := clipped (a i) (b i) p (by dsimp [b]; linarith)
    have eq2 i := clipped (a i) (B i) p (cap i)
    simp_rw [eq1, eq2, sum_sub_distrib]; rw [sums (fun t => max 0 (p - t))]
  · intro i pos _; simp [B, pos.ne', a]
  · dsimp [B, b, a, n]; norm_num
  · refine ⟨1, by decide, by dsimp [n]; omega, ?_⟩
    simp [B, b, a, n]; linarith only [(Nat.cast_nonneg k : (0 : ℝ)≤k)]

end MathlibExt.GameTheory.RouteOutageTwins
