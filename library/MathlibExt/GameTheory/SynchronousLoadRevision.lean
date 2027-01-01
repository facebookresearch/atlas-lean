/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.InformationTheory.RandomFlatOutputError
import Mathlib.Tactic

/-! # Optimal simultaneous dampening for two-machine load balancing -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SynchronousLoadRevision

open MathlibExt.InformationTheory.RandomFlatOutputError

-- For p in [0,1], one more trial stays with probability 1 - p and moves with probability p.
open Finset in
private theorem step (p : ℝ) (h : ℕ) (f : ℕ → ℝ) : binMean p (h + 1) f =
    (1 - p) * binMean p h f + p * binMean p h (fun j => f (j + 1)) := by
  have pascal := sum_choose_succ_mul (fun i j => p ^ i * (1 - p) ^ j * f i) h
  simp only [binMean, atom, mul_sum]
  convert pascal using 1
  · exact sum_congr rfl fun j _ => by ring
  · congr 1 <;> refine sum_congr rfl fun j hj => ?_
    · rw [show h + 1 - j = h - j + 1 by have := mem_range.mp hj; omega, pow_succ]; ring
    · rw [pow_succ]; ring

private theorem moment (h : ℕ) (g p : ℝ) :
    binMean p h (fun j => (g - 2 * (j : ℝ)) ^ 2) =
      (g - 2 * (h : ℝ) * p) ^ 2 + 4 * h * p * (1 - p) := by
  induction h generalizing g with
  | zero => simp [binMean, atom]
  | succ h ih =>
    rw [step]; have shift : (fun j : ℕ => (g - 2 * ((j + 1 : ℕ) : ℝ)) ^ 2) =
        fun j : ℕ => (g - 2 - 2 * (j : ℝ)) ^ 2 := by funext j; push_cast; ring
    rw [shift, ih, ih, Nat.cast_succ]; ring

/-- **The unique optimal revision probability.** Two identical machines initially carry
$h$ and $l$ unit jobs, with $h≥l+2$. Each heavy-machine job would benefit by moving alone.
All $h$ jobs independently decide whether to move to the lighter machine at the same rate
$p∈[0,1]$; light-machine jobs stay put. The unique rate minimizing the expected next squared
load difference is $p_*=(h-l-1)/(2(h-1))$. For any other rate the exact increase in expected
squared difference is $4h(h-1)(p-p_*)^2$. At the optimum the expected squared imbalance
is $(h-l)^2-h(h-l-1)^2/(h-1)$. The rates and costs describe one simultaneous round only:
the expected cost is the binomial mean over the number of movers, the fixed probability is
applied to all pre-update decisions, and an early move does not change another job's probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.14, p. 169, asks about unit jobs and
machine loads. The independent one-round optimizer and penalty are proved here. -/
theorem rate (h l : ℕ) (crowd : l + 2 ≤ h) :
    let g := (h : ℝ) - l; let best := (g - 1) / (2 * ((h : ℝ) - 1))
    let cost := fun p : ℝ => binMean p h (fun j => (g - 2 * (j : ℝ)) ^ 2)
    best ∈ Set.Icc (0 : ℝ) 1 ∧ cost best=g ^ 2 - (h : ℝ) * (g - 1) ^ 2 / ((h : ℝ) - 1) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1, cost p - cost best=4 * (h : ℝ) * (h - 1) * (p - best) ^ 2 ∧
        (cost p=cost best ↔ p=best) := by
  intro g best cost
  have hh : (1 : ℝ)<h := by exact_mod_cast (by omega : 1<h)
  have C : (l : ℝ) + 2 ≤ h := by exact_mod_cast crowd
  have den : 0 < (h : ℝ) - 1 := sub_pos.mpr hh
  have posD : 0 < 2 * ((h : ℝ) - 1) := by positivity
  have eq p : cost p=(g - 2 * (h : ℝ) * p) ^ 2 + 4 * h * p * (1 - p) := moment h g p
  have optimum : cost best=g ^ 2 - (h : ℝ) * (g - 1) ^ 2 / ((h : ℝ) - 1) := by
    rw [eq]; dsimp [best]; field_simp; ring
  refine ⟨⟨div_nonneg (by dsimp [g]; linarith) posD.le,
    (div_le_one posD).2 (by dsimp [g]; linarith [Nat.cast_nonneg (α := ℝ) l])⟩, optimum, ?_⟩
  intro p _; have square : cost p - cost best=4 * (h : ℝ) * (h - 1) * (p - best) ^ 2 := by
    rw [eq, optimum]; dsimp [best]; field_simp; ring
  refine ⟨square,⟨?_, ?_⟩⟩
  · intro tie; have z : 4 * (h : ℝ) * (h - 1) * (p - best) ^ 2=0 := by linarith
    have positive : 0 < 4 * (h : ℝ) * (h - 1) := by positivity
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left positive.ne'))
  · rintro rfl; rfl

end MathlibExt.GameTheory.SynchronousLoadRevision
