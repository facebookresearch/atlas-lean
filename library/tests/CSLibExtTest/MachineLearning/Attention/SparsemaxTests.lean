/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.Sparsemax
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for sparsemax

* For $n \ge 1$ logits $z$, the sparsemax weights are at least as close to the shifted logits
  $w_i = z_i + (1 - \sum_j z_j)/n$ as every probability vector, in squared Euclidean distance with
  the Pythagorean term.
* For $n \ge 1$ logits, adding a constant to every logit leaves the weights unchanged.
* For the logits $(2, 0, 0)$ the weights are $(1, 0, 0)$, while the softmax weight of the first
  logit is $e^2/(e^2 + 2)$.
* For the logits $(1/2, 1/4, 0)$ the weights are $(7/12, 1/3, 1/12)$.

The first two examples assume a nonempty finite set of logits and, for the first, a probability
vector; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.Attention.Sparsemax

open Finset Cslib.MachineLearning.Attention

/-- For $n \ge 1$ logits $z$ and every probability vector $p$, the sparsemax weights $s$ satisfy
$|w - s|^2 + |s - p|^2 \le |w - p|^2$ for the shifted logits $w$. -/
example {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) :
    dist (WithLp.toLp 2 fun i => z i + (1 - ∑ j, z j) / Fintype.card ι : EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (sparsemax z)) ^ 2 +
      dist (WithLp.toLp 2 (sparsemax z) : EuclideanSpace ℝ ι) (WithLp.toLp 2 p) ^ 2 ≤
    dist (WithLp.toLp 2 fun i => z i + (1 - ∑ j, z j) / Fintype.card ι : EuclideanSpace ℝ ι)
        (WithLp.toLp 2 p) ^ 2 :=
  EuclideanSpace.dist_sq_add_le_of_simplex_threshold _ _ _ _ (fun _ => rfl)
    (sparsemax_nonneg_and_sum z).2 ⟨hp0, hp1⟩

/-- For $n \ge 1$ logits, adding a constant to every logit leaves the sparsemax weights unchanged.
-/
example {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (a : ℝ) :
    sparsemax (fun i => z i + a) = sparsemax z := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : (fun j => z j + a + (1 - ∑ k, (z k + a)) / Fintype.card ι) =
      fun j => z j + (1 - ∑ k, z k) / Fintype.card ι := by
    funext j
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  funext i
  unfold sparsemax
  have hi := congrFun hw i
  rw [hi, hw]

/-- For the logits $(2, 0, 0)$ the sparsemax weights are $(1, 0, 0)$, while the softmax weight of
the first logit is $e^2/(e^2 + 2)$. -/
example : sparsemax ![(2 : ℝ), 0, 0] 0 = 1 ∧ sparsemax ![(2 : ℝ), 0, 0] 1 = 0 ∧
    sparsemax ![(2 : ℝ), 0, 0] 2 = 0 ∧
    Real.softmax ![(2 : ℝ), 0, 0] 0 = Real.exp 2 / (Real.exp 2 + 2) := by
  refine ⟨(sparsemax_eq_one_iff _ 0).2 fun j hj => ?_,
    sparsemax_eq_zero_of_le _ (k := 0) (by norm_num),
    sparsemax_eq_zero_of_le _ (k := 0) (by norm_num), ?_⟩
  · fin_cases j
    · exact absurd rfl hj
    all_goals norm_num
  · simp only [Real.softmax, Fin.sum_univ_three]
    norm_num
    ring

/-- For the logits $(1/2, 1/4, 0)$ the sparsemax weights are $(7/12, 1/3, 1/12)$. -/
example : sparsemax ![(1 / 2 : ℝ), 1 / 4, 0] = ![7 / 12, 1 / 3, 1 / 12] := by
  set z : Fin 3 → ℝ := ![1 / 2, 1 / 4, 0]
  have hpos := (sparsemax_pos_iff z).2 (by
    simp only [z, Fin.sum_univ_three]
    have h0 : univ.inf' univ_nonempty z = 0 := by
      apply le_antisymm (inf'_le _ (mem_univ 2)) (le_inf' _ _ fun i _ => ?_)
      fin_cases i <;> norm_num [z]
    rw [h0]
    norm_num)
  have hsum : ∑ j, z j = 3 / 4 := by simp only [z, Fin.sum_univ_three]; norm_num
  have hc : (1 - ∑ k, z k) / (Fintype.card (Fin 3) : ℝ) = 1 / 12 := by
    rw [hsum, Fintype.card_fin]
    norm_num
  set τ := EuclideanSpace.simplexThreshold fun j => z j + 1 / 12 with hτdef
  have hs : ∀ i, sparsemax z i = max (z i + 1 / 12 - τ) 0 := fun i => by
    simp only [sparsemax, hc, hτdef]
  have heq : ∀ i, sparsemax z i = z i + 1 / 12 - τ := fun i => by
    have h := hpos i
    rw [hs] at h ⊢
    rcases le_total (z i + 1 / 12 - τ) 0 with h' | h'
    · rw [max_eq_right h'] at h; exact absurd h (lt_irrefl 0)
    · exact max_eq_left h'
  have hτ : τ = 0 := by
    have h1 := (sparsemax_nonneg_and_sum z).2
    rw [Fin.sum_univ_three, heq 0, heq 1, heq 2] at h1
    simp only [z] at h1
    norm_num at h1
    linarith
  funext i
  rw [heq i, hτ]
  fin_cases i <;> norm_num [z]

end CSLibExtTest.MachineLearning.Attention.Sparsemax
