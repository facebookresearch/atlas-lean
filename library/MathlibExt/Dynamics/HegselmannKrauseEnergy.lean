/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.HegselmannKrause
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy dissipation in synchronous Hegselmann–Krause dynamics

`OpinionEnergy.energy` adds the capped squared distances over ordered pairs of agents.
`OpinionEnergy.dissipation` bounds the cost of moving the agents by the drop in energy.
`OpinionEnergy.trajectory` gives monotonicity and strict descent at nonstationary steps.
-/

@[expose] public noncomputable section

namespace OpinionEnergy

open Finset MathlibExt.Probability.Networks WantedExt.Dynamics.HegselmannKrause
open scoped InnerProductSpace

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {n d : ℕ} {ε : ℝ} {x y : Fin n → E d}

/-- The sum over all ordered pairs, including self-pairs, of squared Euclidean distances
capped at `ε ^ 2`. There is no normalization. -/
def energy (ε : ℝ) (x : Fin n → E d) : ℝ :=
  ∑ i, ∑ j, min (‖x i - x j‖ ^ 2) (ε ^ 2)

/-- One synchronous step, as in `hegselmann_krause_opinion`. Each coordinate takes one
DeGroot step with `confidenceWeights` computed from the old profile `x`. For `ε ≥ 0`, `y i`
is the uniform average of all `x j` at distance at most `ε` from `x i`, including `x i`
itself. For negative `ε` the neighborhoods are empty and all the weights are zero. -/
def updates (ε : ℝ) (x y : Fin n → E d) : Prop :=
  ∀ i k, y i k = degrootOpinion (confidenceWeights ε x) (fun j => x j k) 1 i

/-- The old opinions in an agent's neighborhood sum to its new opinion times the count. -/
private lemma mean (hε : 0 < ε) (h : updates ε x y) (i : Fin n) :
    ∑ j ∈ confidenceNeighbors ε x i, (x j - y i) = 0 := by
  classical
  let S := confidenceNeighbors ε x i
  have hi : i ∈ S := by simp [S, confidenceNeighbors, hε.le]
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr ⟨i, hi⟩
  ext k
  have e : y i k = (S.card : ℝ)⁻¹ * ∑ j ∈ S, x j k := by
    rw [h i k, degrootOpinion_succ 0, degrootOpinion_zero, Finset.mul_sum]
    change (∑ j, confidenceWeights ε x i j * x j k) = _
    simp [confidenceWeights, ite_mul, S]
  change (EuclideanSpace.proj k : E d →L[ℝ] ℝ) (∑ j ∈ S, (x j - y i)) = 0
  rw [map_sum]
  simp only [map_sub, sum_sub_distrib, sum_const, nsmul_eq_mul]
  change (∑ j ∈ S, x j k) - (S.card : ℝ) * y i k = 0
  rw [e, mul_inv_cancel_left₀ hn, sub_self]

/-- For two old opinions `a, b` and new opinions `u, v`, the uncapped energy drop minus
the two inner product terms is the squared norm of the sum of the displacements. -/
private lemma pair_identity (a b u v : E d) :
    ‖a - b‖ ^ 2 - ‖u - v‖ ^ 2 - 2 * ⟪u - a, b - u⟫_ℝ - 2 * ⟪v - b, a - v⟫_ℝ =
      ‖(u - a) + (v - b)‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm]
  ring

/-- The capped energy of `n` opinions in dimension `d` lies between zero and
`n * (n - 1) * ε ^ 2`. The bound also holds for any real `ε` and for `n = 0` or `d = 0`. -/
theorem bounds (ε : ℝ) (x : Fin n → E d) :
    0 ≤ energy ε x ∧ energy ε x ≤ (n : ℝ) * (n - 1 : ℝ) * ε ^ 2 := by
  constructor
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_min (sq_nonneg _) (sq_nonneg _)
  · calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (ε ^ 2 - if j = i then ε ^ 2 else 0) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases h : j = i
        · subst j
          simp [sq_nonneg]
        · simp [h]
      _ = _ := by simp [sum_sub_distrib]; ring

/-- **Quadratic energy dissipation in Hegselmann–Krause dynamics.** For a positive
confidence radius `ε`, let each of `n` agents in Euclidean `d`-space simultaneously move to
the average of the old opinions at distance at most `ε` from its own, including itself.
The decrease in the sum of squared distances capped at `ε ^ 2` over all ordered pairs is at
least four times the sum of the squared displacements. The latter is nonnegative.
The cases of no agents or dimension zero are included here, with both sums zero.

Source: A. Bhattacharyya, M. Braverman, B. Chazelle, and H. L. Nguyen, *On the convergence
of the Hegselmann–Krause system*, Proceedings of the 4th Conference on Innovations in
Theoretical Computer Science (ITCS 2013), ACM, 2013, pp. 61–66,
https://doi.org/10.1145/2422436.2422446, Section 4, Theorem 4.3 (not read; unverified).

Source: M. Roozbehani, A. Megretski, and E. Frazzoli, *Lyapunov analysis of quadratically
symmetric neighborhood consensus algorithms*, Proceedings of the 47th IEEE Conference on
Decision and Control (CDC 2008), IEEE, 2008, pp. 2252–2257, Theorem 2 (not read; unverified). -/
theorem dissipation (hε : 0 < ε) (h : updates ε x y) :
    0 ≤ 4 * ∑ i, ‖y i - x i‖ ^ 2 ∧
    4 * ∑ i, ‖y i - x i‖ ^ 2 ≤ energy ε x - energy ε y := by
  classical
  refine ⟨mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _), ?_⟩
  let D (i : Fin n) := y i - x i
  let C (i j : Fin n) :=
    if j ∈ confidenceNeighbors ε x i then 2 * ⟪D i, x j - y i⟫_ℝ else 0
  have row (i) : ∑ j, C i j = 0 := by
    simp only [C, ← sum_filter]
    rw [← Finset.mul_sum, ← inner_sum]
    simp [mean hε h i]
  -- Retain the diagonal after subtracting the two terms whose sums vanish.
  have pair (i j) : (if i = j then 4 * ‖D i‖ ^ 2 else 0) ≤
      min (‖x i - x j‖ ^ 2) (ε ^ 2) - min (‖y i - y j‖ ^ 2) (ε ^ 2) - C i j - C j i := by
    by_cases he : i = j
    · subst j
      have hi : i ∈ confidenceNeighbors ε x i := by simp [confidenceNeighbors, hε.le]
      have e : x i - y i = -D i := by simp [D]
      simp [C, hi, e, inner_neg_right]
      linarith
    rw [ite_eq_right he]
    by_cases hn : ‖x i - x j‖ ≤ ε
    · have hi : j ∈ confidenceNeighbors ε x i := by
        simp [confidenceNeighbors, norm_sub_rev (x j), hn]
      have hj : i ∈ confidenceNeighbors ε x j := by simp [confidenceNeighbors, hn]
      dsimp only [C, D]
      rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hn 2), ite_eq_left hi, ite_eq_left hj]
      linarith only [pair_identity (x i) (x j) (y i) (y j),
        sq_nonneg ‖(y i - x i) + (y j - x j)‖, min_le_left (‖y i - y j‖ ^ 2) (ε ^ 2)]
    · have hi : j ∉ confidenceNeighbors ε x i := by
        simp [confidenceNeighbors, norm_sub_rev (x j), hn]
      have hj : i ∉ confidenceNeighbors ε x j := by simp [confidenceNeighbors, hn]
      dsimp only [C]
      rw [min_eq_right (pow_le_pow_left₀ hε.le (le_of_not_ge hn) 2), ite_eq_right hi,
        ite_eq_right hj, sub_zero, sub_zero]
      exact sub_nonneg.mpr (min_le_right _ _)
  have total := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j
  have rev : ∑ i, ∑ j, C j i = 0 := by rw [sum_comm]; simp [row]
  simpa [energy, sum_sub_distrib, row, rev, Finset.mul_sum, D] using total

/-- Along `hegselmann_krause_opinion` from any initial profile with `n ≥ 1`, `d ≥ 1` and
`ε > 0`, the capped energy is nonincreasing and decreases strictly at each step where the
profile changes. This is the trajectory consequence of `dissipation`. -/
theorem trajectory [NeZero n] [NeZero d] (hε : 0 < ε) (x₀ : Fin n → E d) :
    let x := (hegselmann_krause_opinion ε hε x₀).1
    Antitone (fun t => energy ε (x t)) ∧
      ∀ t, x (t + 1) ≠ x t → energy ε (x (t + 1)) < energy ε (x t) := by
  let x := (hegselmann_krause_opinion ε hε x₀).1
  have step (t : ℕ) : updates ε (x t) (x (t + 1)) :=
    (hegselmann_krause_opinion ε hε x₀).2.2 t
  constructor
  · apply antitone_nat_of_succ_le
    intro t
    obtain ⟨h₀, h₁⟩ := dissipation hε (step t)
    exact sub_nonneg.mp (h₀.trans h₁)
  · intro t hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have pos : 0 < ∑ j, ‖x (t + 1) j - x t j‖ ^ 2 :=
      sum_pos' (fun _ _ => sq_nonneg _)
        ⟨i, mem_univ _, pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi)) _⟩
    exact sub_pos.mp ((mul_pos (by norm_num) pos).trans_le (dissipation hε (step t)).2)

end OpinionEnergy
