/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.ShiftedSoftmax
public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Max

import all CSLibExt.Algorithms.Lean.Numerical.ShiftedSoftmax
import CSLibExt.ComputerScience.ShiftedSoftmaxRounding
import Mathlib.Tactic.Positivity

/-!
# First-order rounding error of shifted softmax

Proves Theorem 4.3, equation (4.11) of P. Blanchard, D. J. Higham and N. J. Higham,
*Accurately computing the log-sum-exp and softmax functions*, IMA Journal of Numerical Analysis
41(4) (2021), 2311–2330: for any nonempty input $x \in \mathbb{R}^{n+1}$, there are $C \ge 0$
and $u_0 > 0$, depending only on $x$, such that for all $u \in (0, u_0]$, all maximizing
indices $k$, and all $u$-bounded error tuples $e$, the two-pass shifted softmax evaluation
satisfies
$$\|\operatorname{softmax}(x) - \operatorname{eval}(x, k, e)\|_\infty /
  \|\operatorname{softmax}(x)\|_\infty \le (n + 3 + 2\Delta) u + C u^2,$$
where $\Delta = x_k - \min_i x_i$.
-/

namespace Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax

private lemma foldl_filter_ne_eq_foldl_ite {α β : Type*} [DecidableEq α]
    (k : α) (f : β → α → β) (l : List α) (init : β) :
    (l.filter (fun i => i != k)).foldl f init =
      l.foldl (fun s i => if i = k then s else f s i) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a = k
    · subst h
      simp [ih]
    · simp [h, ih]

/-- **First-order relative error of the shifted softmax.** On a nonempty input, the error
coefficient is the dimension plus two plus twice the input spread. The quadratic remainder
is uniform over every choice of maximizing index and over all allowed operation errors.

This is Blanchard, Higham and Higham, *Accurately computing the log-sum-exp and softmax
functions*, IMA Journal of Numerical Analysis 41(4) (2021), 2311–2330, Theorem 4.3,
equation (4.11) for Algorithm 4.1. The sup norm is the standard norm on finite real tuples. -/
public theorem exists_relative_error_le {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ k : Fin (n + 1), (∀ i, x i ≤ x k) →
        ∀ e : Errors (n + 1), e.Bounded u →
          ‖Cslib.MachineLearning.softmax x - eval x k e‖ / ‖Cslib.MachineLearning.softmax x‖ ≤
            ((n + 1 : ℕ) + 2 + 2 * (x k - Finset.univ.inf' Finset.univ_nonempty x)) * u +
              C * u ^ 2 := by
  obtain ⟨C, hC, u₀, hu₀, hbound⟩ :=
    Cslib.MachineLearning.softmax_shifted_rounding_error (n + 1) (Nat.succ_pos n) x
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have hmin : ∀ i, x l ≤ x i := fun i => hl i (Finset.mem_univ i)
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = x l :=
    le_antisymm (Finset.inf'_le x (Finset.mem_univ l)) (Finset.le_inf' _ _ fun i _ => hmin i)
  have hnorm_pos : 0 < ‖Cslib.MachineLearning.softmax x‖ := by
    have hpos : 0 < Cslib.MachineLearning.softmax x 0 := by
      rw [Cslib.MachineLearning.softmax]
      exact div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty)
    exact lt_of_lt_of_le (by simpa [Real.norm_eq_abs, abs_of_pos hpos] using hpos)
      (norm_le_pi_norm (Cslib.MachineLearning.softmax x) 0)
  refine ⟨C, u₀, hC, hu₀, fun u hu hu₀' k hk e he => ?_⟩
  unfold Errors.Bounded at he
  obtain ⟨he_sub, he_exp, he_addW, he_addOne, he_div⟩ := he
  rw [hinf, div_le_iff₀ hnorm_pos]
  set B : ℝ := ((n + 1 : ℕ) + 2 + 2 * (x k - x l)) * u + C * u ^ 2
  have hB_nonneg : 0 ≤ B := by
    have hxlk : 0 ≤ x k - x l := sub_nonneg.mpr (hk l)
    positivity
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB_nonneg hnorm_pos.le)).mpr fun i => ?_
  let order := (List.finRange (n + 1)).filter (fun j => j != k)
  let d := (1 + roundedSum k (roundedWeight x k e) e.addWeight) * (1 + e.addOne i)
  let gHat : Fin (n + 1) → ℝ := fun j => (roundedWeight x k e j / d) * (1 + e.divide j)
  have hfold : order.foldl (fun s j => (s + roundedWeight x k e j) * (1 + e.addWeight j)) 0 =
      roundedSum k (roundedWeight x k e) e.addWeight := by
    rw [roundedSum_eq]
    exact foldl_filter_ne_eq_foldl_ite k
      (fun s j => (s + roundedWeight x k e j) * (1 + e.addWeight j)) (List.finRange (n + 1)) 0
  have heval : Cslib.MachineLearning.IsShiftedSoftmaxEvaluation x k u gHat := by
    refine ⟨order, fun j => (x j - x k) * (1 + e.subtract j), roundedWeight x k e,
      e.subtract, e.exp, e.addWeight, e.divide, e.addOne i, d,
      List.Perm.refl _, he_sub, he_exp, he_addW, he_div, he_addOne i,
      fun _ => rfl, fun j => roundedWeight_eq x k e j, ?_, fun _ => rfl⟩
    simp only [d, hfold]
  have hi := hbound k l hk hmin u hu hu₀' gHat heval
  rw [div_le_iff₀ hnorm_pos] at hi
  have hcoord : (Cslib.MachineLearning.softmax x - eval x k e) i =
      (Cslib.MachineLearning.softmax x - gHat) i := by
    simp only [Pi.sub_apply, eval_apply, gHat, d]
  rw [hcoord]
  exact (norm_le_pi_norm (Cslib.MachineLearning.softmax x - gHat) i).trans hi

end Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax
