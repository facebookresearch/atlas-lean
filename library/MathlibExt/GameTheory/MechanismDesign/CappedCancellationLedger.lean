/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Separating a hidden cancellation allowance from attendance at a venue -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CappedCancellationLedger
open Finset

/-- **Extra refund credited when the cancellation allowance expands by one place.** At
attendance $i$ and guarantee $g$, expanding the allowance from $B$ to $B+1$ adds exactly
one refund when $i+B<g$, and nothing otherwise. With refund amount $r$ per place, let the
extra quote be the expected value of this additional refund. Attendance has masses $w_i$
on $0$ through $n$ and does not change between the two contracts. Base guarantee fees and
spot prices cancel in this comparison. The comparison rule is an input, not a claim of
recovering every attendance frequency from adjacent differences.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, concerns advance purchases
under variable demand. The extra cancellation credit is defined here. -/
def extra (n B : ℕ) (r : ℝ) (w : ℕ → ℝ) (g : ℕ) :=
  r*∑ i ∈ range (n + 1), (if i + B<g then w i else 0)

/-- **A separate spot-price change distinguishes a hidden cap from mean attendance.**
Retain just the terminal extra quote at $M$ and the sum of extra quotes at guarantees
$0$ through $M-1$, with $n+B<M$. If the refund rate is positive and the attendance
weights sum to one, these readings equal $r$ and $r(M-1-B-\mu)$, where $\mu$ is mean
attendance. With no guaranteed places an independent known positive change $e$ in spot
price changes the expected charge by $e\mu$. The three aggregate readings thus recover
the allowance, refund rate and mean, not the full attendance histogram. Without the
spot experiment, equality of the first two readings instead identifies the refund amount
and only the *sum* of the allowance and mean. Both candidate caps must fit the observation
range. Their ordinary spot prices need not agree.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, poses a stocking decision.
The aggregate-quote ambiguity and its separation by the spot probe are derived here. -/
theorem calibrate (n M B K : ℕ) (w v : ℕ → ℝ) (r R s S e : ℝ)
    (bound : n + B < M) (otherBound : n + K < M) (refund : 0 < r) (probe : 0 < e)
    (unit : (∑ i ∈ range (n + 1), w i) = 1) (other : (∑ i ∈ range (n + 1), v i) = 1) :
    let mean := fun (f : ℕ → ℝ) => ∑ i ∈ range (n + 1), f i * i
    let strip := fun b t f => ∑ g ∈ range M, extra n b t f g
    let spot := fun (p : ℝ) (f : ℕ → ℝ) => ∑ i ∈ range (n + 1), f i * ((p + e) * i - p * i)
    let paired := extra n B r w M=extra n K R v M ∧ strip B r w=strip K R v
    extra n B r w M=r ∧ strip B r w=r * ((M : ℝ) - 1 - B - mean w) ∧
      (B : ℝ)=(M : ℝ) - 1 - strip B r w / (extra n B r w M) - spot s w / e ∧
      (paired ↔ r=R ∧ (B : ℝ) + mean w=K + mean v) ∧
      (paired ∧ spot s w=spot S v ↔ r=R ∧ B=K ∧ mean w=mean v) := by
  classical
  intro mean strip spot paired
  have terminal b (t : ℝ) (f : ℕ → ℝ) (room : n + b < M) (one : (∑ i ∈ range (n + 1), f i)=1) :
      extra n b t f M=t := by
    dsimp [extra]
    have h : (∑ i ∈ range (n + 1), (if i + b<M then f i else 0))=
        ∑ i ∈ range (n + 1), f i := by
      apply sum_congr rfl; intro i hi; have := mem_range.mp hi; rw [ite_eq_left (by omega)]
    rw [h, one, mul_one]
  have total b (t : ℝ) (f : ℕ → ℝ) (room : n + b < M) (one : (∑ i ∈ range (n + 1), f i)=1) :
      strip b t f=t * ((M : ℝ) - 1 - b - mean f) := by
    dsimp only [strip, extra]; rw [← mul_sum, sum_comm]; congr 1
    have cell i (hi : i ∈ range (n + 1)) :
        (∑ j ∈ range M, (if i + b<j then f i else 0))=((M : ℝ) - 1 - b) * f i - f i * i := by
      have h : (range M).filter (fun j => i + b<j)=Ico (i + b + 1) M := by
        ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
      have ib : i + b + 1 ≤ M := by have := mem_range.mp hi; omega
      rw [← sum_filter, h, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub ib]; push_cast; ring
    rw [sum_congr rfl cell, sum_sub_distrib,← mul_sum, one, mul_one]
  have spotLaw p f : spot p f=e * mean f := by
    dsimp [spot, mean]; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have last := terminal B r w bound unit; have area := total B r w bound unit
  have same : paired ↔ r=R ∧ (B : ℝ) + mean w=K + mean v := by
    dsimp only [paired]
    rw [last, terminal K R v otherBound other, area, total K R v otherBound other]
    constructor
    · rintro ⟨rfl, h⟩; have eq := mul_left_cancel₀ refund.ne' h
      exact ⟨rfl, by linarith only [eq]⟩
    · rintro ⟨rfl, eq⟩; refine ⟨rfl, ?_⟩; congr 1; linarith only [eq]
  refine ⟨last, area, ?_, same, ?_⟩
  · rw [last, area, spotLaw]; field_simp; ring
  · rw [same, spotLaw, spotLaw]; constructor
    · rintro ⟨⟨rate, shift⟩, measure⟩; have mu := mul_left_cancel₀ probe.ne' measure
      have bk : (B : ℝ)=K := by linarith only [mu, shift]
      exact ⟨rate, by exact_mod_cast bk, mu⟩
    · rintro ⟨rate, rfl, mu⟩; rw [mu]; exact ⟨⟨rate, rfl⟩, rfl⟩

end MathlibExt.GameTheory.CappedCancellationLedger
