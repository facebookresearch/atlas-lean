/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ProposalConcentration
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Exponential tracking for weighted families surviving the proposal exposure
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Two tails for untouched weighted items.** Independently mark proposal $i$ with rational
probability $p_i\in[0,1]$. Item $e\in T$ has nonnegative weight $v_e$ and survives if no index in
$A_e$ is marked. Put $I_i=\sum_{e\in T:i\in A_e}v_e$, and suppose $I_i\le c$ for a nonnegative
upper bound $c$, with $\sum_i p_i I_i\le V$. The surviving weight $X$ has mean $\mu=\sum_{e\in
T}v_e\prod_{i\in A_e}(1-p_i)$. For $t\ge0$ and $tc\le1$, each event $X\ge\mu+u$ and $X\le\mu-u$
has probability at most $\exp(t^2cV-tu)$. Item neighborhoods need not be disjoint.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; surviving weighted tests and bounded differences)][glockKuhnLoOsthus2023]. -/
public theorem proposal_survival_tails {m : ℕ} {E : Type*} (p : Fin m → ℚ)
    (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (T : Finset E) (v : E → ℝ) (nn : ∀ e ∈ T, 0 ≤ v e)
    (A : E → Finset (Fin m)) (c V t u : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) (small : t * c ≤ 1) :
    let impact := fun i ↦ ∑ e ∈ T, if i ∈ A e then v e else 0
    (∀ i, impact i ≤ c) → (∑ i, (p i : ℝ) * impact i) ≤ V →
    let X := fun b : Fin m → Bool ↦ ∑ e ∈ T, if ∀ i ∈ A e, b i = false then v e else 0
    let avg := ∑ e ∈ T, v e * ∏ i ∈ A e, (1 - (p i : ℝ))
    proposalMean p X = avg ∧
      (∑ b, if avg + u ≤ X b then (proposalMass p b : ℝ) else 0) ≤
        Real.exp (t ^ 2 * c * V - t * u) ∧
      (∑ b, if X b ≤ avg - u then (proposalMass p b : ℝ) else 0) ≤
        Real.exp (t ^ 2 * c * V - t * u) := by
  classical
  intro impact limit total X avg
  have mean : proposalMean p X = avg := by
    dsimp only [proposalMean,X,avg]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    have law : (∑ b : Fin m → Bool, if ∀ i ∈ A e, b i = false then (proposalMass p b : ℝ) else 0) =
        ∏ i ∈ A e, (1 - (p i : ℝ)) := by
      have raw := congrArg (fun x : ℚ ↦ (x : ℝ)) (proposal_prescription p ∅ (A e) (by simp))
      simpa only [Finset.notMem_empty, false_implies, implies_true, true_and, Finset.prod_empty,
        one_mul, Rat.cast_sum, apply_ite, Rat.cast_zero, Rat.cast_prod, Rat.cast_sub, Rat.cast_one]
        using raw
    rw [← law, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
    by_cases untouched : ∀ i ∈ A e, b i = false <;> simp [untouched, mul_comm]
  have nonneg (i) : 0 ≤ impact i := Finset.sum_nonneg fun e he ↦ by
    split_ifs <;> first | exact nn e he | exact le_rfl
  have flip (i : Fin m) (b b' : Fin m → Bool) (agree : ∀ j, j ≠ i → b j = b' j) :
      |X b - X b'| ≤ impact i := by
    dsimp only [X,impact]; rw [← Finset.sum_sub_distrib]; apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum; intro e he
    by_cases hit : i ∈ A e
    · rw [ite_eq_left hit]; split_ifs <;> simp [abs_of_nonneg (nn e he), nn e he]
    · have iff : (∀ j ∈ A e, b j = false) ↔ ∀ j ∈ A e, b' j = false := by
        have h (j) (hj : j ∈ A e) := agree j (fun eq ↦ hit (eq ▸ hj))
        exact ⟨fun a j hj ↦ (h j hj) ▸ a j hj,fun a j hj ↦ (h j hj).symm ▸ a j hj⟩
      rw [ite_eq_right hit]; by_cases yes : ∀ j ∈ A e, b j = false
      · rw [ite_eq_left yes, ite_eq_left (iff.mp yes), sub_self, abs_zero]
      · rw [ite_eq_right yes, ite_eq_right (mt iff.mpr yes), sub_self, abs_zero]
  have localScale (i) : t * impact i ≤ 1 := (mul_le_mul_of_nonneg_left (limit i) ht).trans small
  have variance : (∑ i, (p i : ℝ) * (impact i)^2) ≤ c * V := calc
    _ ≤ ∑ i, c * ((p i : ℝ) * impact i) := Finset.sum_le_sum fun i _ ↦ by
      have pm : 0 ≤ (p i : ℝ) := by exact_mod_cast (valid i).1
      nlinarith [mul_le_mul_of_nonneg_left (limit i) (mul_nonneg pm (nonneg i))]
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left total hc
  have grow := Real.exp_le_exp.mpr (sub_le_sub_right
    (mul_le_mul_of_nonneg_left variance (sq_nonneg t)) (t*u))
  have upper := proposal_deviation p impact X valid t u ht localScale flip
  have lower := proposal_deviation p impact (fun b ↦ -X b) valid t u ht localScale
    (fun i b b' eq ↦ by simpa only [neg_sub_neg,abs_sub_comm (X b') (X b)] using flip i b b' eq)
  have negMean : proposalMean p (fun b ↦ -X b) = -avg := by
    rw [← mean]; simp only [proposalMean, mul_neg, Finset.sum_neg_distrib]
  rw [mean] at upper; rw [negMean] at lower
  refine ⟨mean,upper.trans (by convert grow using 1; ring_nf),?_⟩
  apply le_trans _ (lower.trans (by convert grow using 1; ring_nf))
  apply le_of_eq; apply Finset.sum_congr rfl; intro b _
  by_cases fail : X b ≤ avg - u
  · rw [ite_eq_left fail,ite_eq_left (by linarith : -avg + u ≤ -X b)]
  · rw [ite_eq_right fail,ite_eq_right (by linarith : ¬ -avg + u ≤ -X b)]

end MathlibExt.Combinatorics.UniversalCycles
