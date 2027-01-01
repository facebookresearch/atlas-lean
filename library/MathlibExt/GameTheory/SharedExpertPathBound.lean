/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # A comparator-path certificate for multiplicative weights with sharing -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SharedExpertPathBound

open Finset

/-- **Transition-sharing update.** On each round $t$, expert $i$ multiplies its current
weight by its nonnegative factor $g_{ti}$ and sends a fraction $K_{tij}$ to expert $j$.
Nonnegative kernels with row sums one preserve the total updated weight. Losses can be
encoded by $g_{ti}=\exp(-\eta\ell_{ti})$ with positive learning rate $\eta$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (18.8), p. 318, gives a multiplicative
update without transfers between experts. The shared update is defined here. -/
def update {I : Type*} [Fintype I] (w g : I → ℝ) (K : I → I → ℝ) (j : I) := ∑ i, w i * g i * K i j

/-- **Final potential dominates each switching path.** With nonnegative initial weights,
multipliers and row-stochastic transitions on a finite set of experts, the final total
weight is at least the product of the initial weight of a path and its successive factors
and transition probabilities. The same lower bound already holds for the weight at the
path's last expert. It is valid for any finite horizon, including zero, and does not require
strict positivity. On each round the new total is precisely the sum of pre-transfer weights.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (18.8), p. 318, gives exponential weight
multiplication. The switching comparator certificate is proved here. -/
theorem path_bound {I : Type*} [Fintype I] (w g : ℕ → I → ℝ) (K : ℕ → I → I → ℝ)
    (init : ∀ i, 0 ≤ w 0 i) (pos : ∀ t i, 0 ≤ g t i) (nn : ∀ t i j, 0 ≤ K t i j)
    (stoch : ∀ t i, (∑ j, K t i j) = 1) (step : ∀ t j, w (t + 1) j = update (w t) (g t) (K t) j)
    (r : ℕ → I) (T : ℕ) : let mass := fun t => ∑ i, w t i
    let P := w 0 (r 0)*∏ t ∈ range T, (g t (r t) * K t (r t) (r (t + 1)))
    P ≤ w T (r T) ∧ w T (r T) ≤ mass T ∧ ∀ t, mass (t + 1) = ∑ i, w t i * g t i := by
  intro mass P
  have positive (t : ℕ) (i : I) : 0 ≤ w t i := by
    induction t generalizing i with
    | zero => exact init i
    | succ t ih =>
      rw [step]; apply sum_nonneg; intro j _
      exact mul_nonneg (mul_nonneg (ih j) (pos t j)) (nn t j i)
  have bound : P ≤ w T (r T) := by
    dsimp only [P]; induction T with
    | zero => simp
    | succ t ih =>
      rw [prod_range_succ,← mul_assoc, step]
      have mul := mul_le_mul_of_nonneg_right ih
        (mul_nonneg (pos t (r t)) (nn t (r t) (r (t + 1))))
      apply mul.trans; rw [← mul_assoc]
      apply single_le_sum (s := univ) (f := fun i => w t i * g t i * K t i (r (t + 1)))
      · intro i _; exact mul_nonneg (mul_nonneg (positive t i) (pos t i)) (nn t i _)
      · exact mem_univ _
  refine ⟨bound, single_le_sum (fun i _ => positive T i) (mem_univ _), ?_⟩
  intro t; dsimp [mass]; simp_rw [step, update]; rw [sum_comm]; simp_rw [← mul_sum, stoch, mul_one]

/-- **Logarithmic switching cost.** For exponential loss factors at rate $\eta>0$, a path with
positive initial mass and positive transitions along its used edges has log potential loss at most
its cumulative loss times $\eta$ minus the log of its initial weight times its path transition
product, which is a prior probability if the initial mass is one. More precisely
$-\log W_T≤\eta\sum_t\ell_{t,r_t}-\log w_{0,r_0}-\sum_t\log K_{t,r_t,r_{t+1}}$. Here $W_T$ is final
total weight; the statement is not an expected learner-loss bound. Unused transitions can be zero
and losses can be arbitrary real numbers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (18.8), p. 318, specifies exponential
loss factors for fixed actions. The path-prior logarithmic bound is proved here. -/
theorem log_bound {I : Type*} [Fintype I] (w loss : ℕ → I → ℝ) (K : ℕ → I → I → ℝ)
    (η : ℝ) (init : ∀ i, 0 ≤ w 0 i) (nn : ∀ t i j, 0 ≤ K t i j) (stoch : ∀ t i, (∑ j, K t i j) = 1)
    (step : ∀ t j, w (t + 1) j = update (w t) (fun i => Real.exp (-η * loss t i)) (K t) j)
    (r : ℕ → I) (T : ℕ) (start : 0 < w 0 (r 0)) (moves : ∀ t < T, 0 < K t (r t) (r (t + 1))) :
    -Real.log (∑ i, w T i) ≤ η * (∑ t ∈ range T, loss t (r t)) - Real.log (w 0 (r 0))-
      ∑ t ∈ range T, Real.log (K t (r t) (r (t + 1))) := by
  let g := fun t i => Real.exp (-η * loss t i)
  have bound := path_bound w g K init (fun t i => (Real.exp_pos _).le) nn stoch step r T
  let a := fun t => g t (r t) * K t (r t) (r (t + 1))
  have pos (t) (ht : t ∈ range T) : 0 < a t := mul_pos (Real.exp_pos _) (moves t (mem_range.mp ht))
  have h := Real.log_le_log (mul_pos start (prod_pos pos)) (bound.1.trans bound.2.1)
  change Real.log (w 0 (r 0)*∏ t ∈ range T, a t) ≤ _ at h
  rw [Real.log_mul start.ne' (prod_pos pos).ne', Real.log_prod (fun t ht => (pos t ht).ne')] at h
  have eq (t) (ht : t ∈ range T) : Real.log (a t) =
      -η * loss t (r t) + Real.log (K t (r t) (r (t + 1))) := by
    dsimp [a, g]
    rw [Real.log_mul (Real.exp_pos _).ne' (moves t (mem_range.mp ht)).ne', Real.log_exp]
  rw [sum_congr rfl eq, sum_add_distrib,← mul_sum] at h; linarith

end MathlibExt.GameTheory.SharedExpertPathBound
