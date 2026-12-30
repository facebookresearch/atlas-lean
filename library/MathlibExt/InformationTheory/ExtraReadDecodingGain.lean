/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Marginal decoding value of a noisy bit read

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, stochastic errors and decoding, pp. 132–134. Vadhan distinguishes stochastic errors and
worst-case decoding. This finite Bayes decision calculation assumes conditional crossover
probabilities rather than a Hamming-radius guarantee.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ExtraReadDecodingGain
open Finset

/-- **Mass of incorrectly decoded transcripts.** In one transcript cell let $a$ be the joint
weight of the transcript and bit zero, and $b$ that of the transcript and bit one. A
deterministic decision pays the weight opposite its chosen bit (`true` pays $a$, `false` pays
$b$): its misclassified mass in that cell. The best possible cost in that cell is the smaller
weight, including ties.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, stochastic errors and decoding, pp. 132–134. Vadhan introduces decoding after noisy
transmission. Here performance is total misclassified mass under supplied joint weights; it is
the average bit error when the weights sum to one. -/
def cost (a b : ℝ) (guess : Bool) := if guess then a else b

/-- **An extra noisy read clips the old cell error.** For a finite transcript alphabet, let
$a_y$ and $b_y$ be the nonnegative joint weights of transcript $y$ with bit zero and with bit
one (not normalised). Suppose a new read, conditional on the transcript and the bit, crosses
over with the supplied probability $e_y$ between zero and one half. All errors are total
misclassified mass: the average bit error when the weights sum to one, and that average times
the total for any other positive total mass. The post-read minimum misclassified mass in each
cell is exactly the smaller of the old minimum $\min(a_y,b_y)$ and the cost $e_y(a_y+b_y)$ of
following only the new read there. Thus no deterministic decoder of transcript and new read
beats the sum of these cell minima, and some such decoder attains it. The total strictly
improves on the old total iff at least one cell benefits strictly; impossible cells and
decision ties need no exceptions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, stochastic errors and decoding, pp. 132–134. Vadhan discusses stochastic errors as
distinct from worst-case changes. The reduction in optimal misclassified mass here uses the two
joint weights and the known crossover rates. -/
theorem improve {Y : Type*} [Fintype Y] (a b e : Y → ℝ) (pa : ∀ y, 0 ≤ a y) (pb : ∀ y, 0 ≤ b y)
    (pe : ∀ y, 0 ≤ e y ∧ e y ≤ 1 / 2) :
    let old := fun y ↦ min (a y) (b y); let newRead := fun y ↦ e y*(a y+b y)
    let risk := fun g : Y → Bool → Bool ↦ ∑ y : Y,
      (cost ((1-e y)*a y) (e y*b y) (g y false)+cost (e y*a y) ((1-e y)*b y) (g y true))
    (∀ g,(∑ y,min (old y) (newRead y)) ≤ risk g) ∧
      (∃ g,risk g=(∑ y,min (old y) (newRead y))) ∧
      ((∑ y,min (old y) (newRead y)) < (∑ y,old y) ↔ ∃ y,newRead y < old y) := by
  classical
  intro old newRead risk
  let best := fun (x z : ℝ) ↦ decide (x ≤ z)
  have exactBest (x z : ℝ) : cost x z (best x z)=min x z := by
    by_cases h : x ≤ z <;> simp [cost,best,h,min_def]
  have lb (x z : ℝ) (b : Bool) : min x z ≤ cost x z b := by cases b <;> simp [cost]
  have cell (y) :
      min ((1-e y)*a y) (e y*b y)+min (e y*a y) ((1-e y)*b y)=min (old y) (newRead y) := by
    have anti : newRead y ≤ (1-e y)*(a y+b y) := by
      dsimp [newRead]; apply mul_le_mul_of_nonneg_right _ (add_nonneg (pa y) (pb y))
      linarith [(pe y).2]
    dsimp [old,newRead] at *; simp only [min_def]; split_ifs <;> nlinarith
  constructor
  · intro g; apply sum_le_sum; intro y _; rw [← cell]; exact add_le_add (lb _ _ _) (lb _ _ _)
  constructor
  · let g := fun y (v : Bool) ↦ if v then best (e y*a y) ((1-e y)*b y) else
        best ((1-e y)*a y) (e y*b y)
    exact ⟨g,by dsimp [risk,g]; simp_rw [exactBest,cell]⟩
  · constructor
    · intro h; by_contra! none; have eq y := min_eq_left (none y); simp_rw [eq] at h
      exact (lt_irrefl _ h)
    · rintro ⟨y,h⟩; exact sum_lt_sum (fun i _ ↦ min_le_left ..)
        ⟨y,mem_univ _,lt_of_le_of_lt (min_le_right ..) h⟩

end MathlibExt.InformationTheory.ExtraReadDecodingGain
