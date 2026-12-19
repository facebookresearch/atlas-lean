/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.ZeroSumMinimax
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Optimal play in the Plus One game -/

public section

namespace MathlibExt.GameTheory.PlusOne

open Convexity Matrix Finset

-- Separate the first three actions from those outside the proposed support.
private abbrev Action (n : ℕ) := Fin 3 ⊕ Fin n
private def index {n : ℕ} : Action n → ℕ := Sum.elim Fin.val (fun i ↦ 3 + i.val)
private def gain (i j : ℕ) : ℝ :=
  if i < j then (if i + 1 = j then -1 else 2)
  else if j < i then (if j + 1 = i then 1 else -2) else 0

/-- **Plus One payoffs.** Each player names one of $n+3$ consecutive integers. Equal choices
pay zero. When they differ by one, the higher choice receives one unit from the lower; for a
larger gap the higher choice pays two. The entries give the first player's receipts.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §2.4.3, Example 2.4.2, pp. 39–40, specifies transfers by the
signed difference of the two chosen integers. The indexing here starts at zero and represents a
set of at least three consecutive choices. -/
def payoff (n : ℕ) : Matrix (Fin 3 ⊕ Fin n) (Fin 3 ⊕ Fin n) ℝ :=
  Matrix.of fun i j ↦ gain (index i) (index j)

private noncomputable def weight {n : ℕ} : Action n → ℝ :=
  Sum.elim (fun i ↦ if i = 1 then 1 / 2 else 1 / 4) (fun _ ↦ 0)

/-- **Three-point mixture in Plus One.** From the smallest action upwards put probabilities
$1/4,1/2,1/4$ on the first three actions and zero on all others.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §2.4.3, Example 2.4.2, pp. 40–41, reduces the game to its
three least actions and obtains weights $(1/4,1/2,1/4)$. The definition here embeds that mixture
in the full action set by giving every remaining action zero weight. -/
noncomputable def mix (n : ℕ) : StdSimplex ℝ (Fin 3 ⊕ Fin n) where
  weights := Finsupp.equivFunOnFinite.symm weight
  nonneg i := by cases i with
                 | inl j => fin_cases j <;> norm_num [weight]
                 | inr j => simp [weight]
  total := by norm_num [Finsupp.sum_fintype, Fintype.sum_sum_type, Fin.sum_univ_three, weight]

private theorem rowValue {n : ℕ} (i : Action n) :
    (payoff n *ᵥ (mix n).weights) i = match i with
      | .inl _ => 0
      | .inr k => if k.val = 0 then -5 / 4 else -2 := by
  cases i with
  | inl j => fin_cases j <;> norm_num [payoff, mix, weight, index, gain, mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_three]
  | inr k =>
    simp [payoff, mix, weight, index, gain, mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_three, Matrix.of_apply]
    split_ifs <;> norm_num <;> omega

private theorem rowNonpos {n : ℕ} (i : Action n) : (payoff n *ᵥ (mix n).weights) i ≤ 0 := by
  rw [rowValue]; cases i <;> simp
  split <;> norm_num

private theorem swap {n : ℕ} (p q : StdSimplex ℝ (Action n)) :
    p.weights ⬝ᵥ (payoff n *ᵥ q.weights) = -(q.weights ⬝ᵥ (payoff n *ᵥ p.weights)) := by
  have hs : (payoff n)ᵀ = -(payoff n) := by
    ext i j
    change gain (index j) (index i) = -gain (index i) (index j)
    unfold gain; split_ifs <;> norm_num <;> omega
  rw [← dotProduct_transpose_mulVec, hs, neg_mulVec, dotProduct_neg]

private theorem uniqueRow {n : ℕ} (p : StdSimplex ℝ (Action n))
    (hp : ∀ q : StdSimplex ℝ (Action n), 0 ≤ p.weights ⬝ᵥ (payoff n *ᵥ q.weights)) : p = mix n := by
  have hneg (i : Action n) : p.weights i * (payoff n *ᵥ (mix n).weights) i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (p.weights_nonneg _) (rowNonpos _)
  have hz : ∑ i, p.weights i * (payoff n *ᵥ (mix n).weights) i = 0 :=
    le_antisymm (sum_nonpos fun i _ ↦ hneg i) (hp _)
  have ht (j : Fin n) : p.weights (.inr j) = 0 := by
    have hh := (sum_eq_zero_iff_of_nonpos fun i _ ↦ hneg i).mp hz (.inr j) (mem_univ _)
    rw [rowValue] at hh
    change p.weights (.inr j) * (if j.val = 0 then -5 / 4 else -2) = 0 at hh
    split at hh <;> exact (mul_eq_zero.mp hh).resolve_right (by norm_num)
  have test (j : Fin 3) := hp (StdSimplex.single (.inl j))
  simp only [StdSimplex.weights_single, Finsupp.single_eq_pi_single, mulVec_single_one,
    dotProduct, Fintype.sum_sum_type, ht, zero_mul, sum_const_zero, add_zero,
    Fin.sum_univ_three, Matrix.col_apply] at test
  have h0 := test 0; have h1 := test 1; have h2 := test 2
  norm_num [payoff, index, gain] at h0 h1 h2
  have hs := p.total_of_fintype
  simp only [Fintype.sum_sum_type, ht, sum_const_zero, add_zero, Fin.sum_univ_three] at hs
  apply StdSimplex.ext
  ext i
  cases i with
  | inr j => simp [ht, mix, weight]
  | inl j => fin_cases j <;> norm_num [mix, weight] <;> linarith

/-- **Optimal play in Plus One.** With at least three actions, the game has value zero. Each
player's unique optimal strategy puts $1/4,1/2,1/4$ on the three smallest actions in order:
it is the only row strategy guaranteeing at least zero and the only column strategy holding
the row payoff to at most zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §2.4.3, Example 2.4.2, Claim 2.4.3 and the calculation
following (2.7), pp. 39–41, give value zero and the optimal mixture on the reduced three actions.
Uniqueness against all lotteries in the full game, not just the reduced one, is proved here. -/
theorem optimal_strategies (n : ℕ) :
    let u := fun p q : StdSimplex ℝ (Fin 3 ⊕ Fin n) ↦ p.weights ⬝ᵥ (payoff n *ᵥ q.weights)
    u (mix n) (mix n) = 0 ∧ (∀ p, (∀ q, 0 ≤ u p q) ↔ p = mix n) ∧
      ∀ q, (∀ p, u p q ≤ 0) ↔ q = mix n := by
  intro u
  have hc (p : StdSimplex ℝ (Action n)) : u p (mix n) ≤ 0 :=
    sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (p.weights_nonneg _) (rowNonpos _)
  have hr (q : StdSimplex ℝ (Action n)) : 0 ≤ u (mix n) q := by
    change 0 ≤ (mix n).weights ⬝ᵥ _; rw [swap]; exact neg_nonneg.mpr (hc q)
  refine ⟨le_antisymm (hc _) (hr _), fun p ↦ ⟨uniqueRow p, fun he ↦ he ▸ hr⟩, fun q ↦ ⟨?_, ?_⟩⟩
  · intro hq
    exact uniqueRow q fun p ↦ (swap q p) ▸ neg_nonneg.mpr (hq p)
  · rintro rfl; exact hc

end MathlibExt.GameTheory.PlusOne
