/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

/-! # The gradient of an option's final state with respect to its termination probabilities

An option follows a Markov chain with transition matrix `p` on a finite set `S` of states and
stops in a state `y` with probability `β y`. With `B = diagonal β` and `C = diagonal (1 - β)`, two
models of the discounted probability that the option started in `x` stops in `f` are compared:

* termination on arrival (`arrivalTermination`, written `P°`): the option moves, then stops in the
  state it arrives at with probability `β`, each move being discounted by `γ`. So
  `P° = γ p B + γ p C P°`, and `P° = V B`, where `V = (1 - γ p C)⁻¹ γ p` (`arrivalVisits`) counts
  the discounted arrivals before stopping;
* termination allowed in the start state (`startTermination`, written `P̃`): the option first
  stops in its current state with probability `β`, and otherwise moves. So `P̃ = B + γ C p P̃`, and
  `P̃ = U B`, where `U = (1 - γ C p)⁻¹` (`startVisits`) counts the discounted visits.

They are related by `P° = γ p P̃` and `P̃ = B + C P°` (`termination_recursion`).

* `hasDerivAt_termination`: if `β` depends on a real parameter and is differentiable at `θ`, and
  `1 - γ p C` is invertible there, then `P°` and `P̃` are differentiable at `θ`, with
  `dP° = V dB (1 - P°)` and `dP̃ = U dB (1 - P°)`. In logarithmic form, `dP°` has no factor
  `1 / (1 - β)`, while `dP̃` has one.
* `hasDerivAt_final_entropy`: with `γ = 1`, a stochastic `p` and `0 < β < 1`, the derivatives of the
  entropies of the laws of the final state of both models, and, for both models, an identity by
  which a second term of these derivatives, in expanded form, has mean zero over the start states.
* `det_ne_zero_of_lt_one`: if `p ≥ 0` has row sums at most `1`, then `1 - γ p C` is invertible when
  `0 ≤ γ < 1` and `0 ≤ β ≤ 1`, or when `0 ≤ γ ≤ 1` and `0 < β ≤ 1`; `sum_arrivalTermination`: with
  `γ = 1` and a stochastic `p`, the rows of `P°` sum to `1`.

The derivatives come from exact differences: for two termination functions `β₁` and `β₀`,
`P°(β₁) - P°(β₀) = V(β₁) diagonal (β₁ - β₀) (1 - P°(β₀))` and
`P̃(β₁) - P̃(β₀) = U(β₁) diagonal (β₁ - β₀) (1 - P°(β₀))`, together with the continuity of the
matrix inverse (`continuousAt_matrix_inv`). For the entropies, a final state of mass `0` keeps mass
`0` near `θ`: the start states from which it has mass `0` form a set that the chain cannot leave
and on which the recursion is a strict contraction.

The source recalls both models and works with the second one, with `γ = 1`: its gradient of
`P̃` is item 4 of `hasDerivAt_termination` with `γ = 1`. For termination on arrival the factor
`1 / (1 - β)` disappears.

## References

* [A. Harutyunyan, W. Dabney, D. Borsa, N. Heess, R. Munos and D. Precup, *The Termination
  Critic*, arXiv:1902.09996, 2019][harutyunyan2019termination] (read: Sections 2 and 3, Section 4.2
  and the appendix).
-/

@[expose] public section

open Matrix Finset Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.OptionTermination

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The discounted arrivals of an option with termination on arrival, `(1 - γ p C)⁻¹ γ p` with
`C = diagonal (1 - β)`: entry `(x, y)` is the expected discounted number of arrivals in `y` before
the option started in `x` stops, if it stops in a state `z` it arrives at with probability `β z`.
This meaning holds when `p` is stochastic, `0 ≤ β ≤ 1`, and either `0 ≤ γ < 1`, or `0 ≤ γ ≤ 1` and
`β > 0`. The value is `0` when `1 - γ p C` is not invertible.

Source: introduced here, for the option model with termination on arrival that [A. Harutyunyan, W.
Dabney, D. Borsa, N. Heess, R. Munos and D. Precup, *The Termination Critic*, arXiv:1902.09996,
2019][harutyunyan2019termination] recalls (read: Section 2). -/
noncomputable def arrivalVisits (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ) : Matrix S S ℝ :=
  (1 - γ • p * diagonal (1 - β))⁻¹ * (γ • p)

/-- The final-state probabilities of an option with termination on arrival, `(1 - γ p C)⁻¹ γ p B`
with `B = diagonal β` and `C = diagonal (1 - β)`: entry `(x, f)` is the discounted probability that
the option started in `x` stops in `f`. This meaning holds when `p` is stochastic, `0 ≤ β ≤ 1`, and
either `0 ≤ γ < 1`, or `0 ≤ γ ≤ 1` and `β > 0`. When `1 - γ p C` is invertible, it is the unique
solution of `P = γ p B + γ p C P`.

Source: [A. Harutyunyan, W. Dabney, D. Borsa, N. Heess, R. Munos and D. Precup, *The Termination
Critic*, arXiv:1902.09996, 2019][harutyunyan2019termination] (read: Section 2), which recalls this
model through its recursion; the definition through the inverse matrix is introduced here. -/
noncomputable def arrivalTermination (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ) : Matrix S S ℝ :=
  arrivalVisits p γ β * diagonal β

/-- The discounted visits of an option that may stop in its start state, `(1 - γ C p)⁻¹` with
`C = diagonal (1 - β)`: entry `(x, y)` is the expected discounted number of visits to `y`, the start
state included, before the option started in `x` stops. This meaning holds when `p` is stochastic,
`0 ≤ β ≤ 1`, and either `0 ≤ γ < 1`, or `0 ≤ γ ≤ 1` and `β > 0`. The value is `0` when `1 - γ C p`
is not invertible.

Source: [A. Harutyunyan, W. Dabney, D. Borsa, N. Heess, R. Munos and D. Precup, *The Termination
Critic*, arXiv:1902.09996, 2019][harutyunyan2019termination] (read: the appendix), where it is, with
`γ = 1`, the sum over `k` of the probabilities that the option moves from `x` to `y` in `k` steps
without stopping; the inverse matrix and the discount are introduced here. -/
noncomputable def startVisits (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ) : Matrix S S ℝ :=
  (1 - γ • diagonal (1 - β) * p)⁻¹

/-- The final-state probabilities of an option that may stop in its start state, `(1 - γ C p)⁻¹ B`
with `B = diagonal β` and `C = diagonal (1 - β)`: entry `(x, f)` is the discounted probability that
the option started in `x` stops in `f`. This meaning holds when `p` is stochastic, `0 ≤ β ≤ 1`, and
either `0 ≤ γ < 1`, or `0 ≤ γ ≤ 1` and `β > 0`. When `1 - γ C p` is invertible, it is the unique
solution of `P̃ = B + γ C p P̃`.

Source: [A. Harutyunyan, W. Dabney, D. Borsa, N. Heess, R. Munos and D. Precup, *The Termination
Critic*, arXiv:1902.09996, 2019][harutyunyan2019termination] (read: Section 2), whose option model
it is, with `γ = 1`; the definition through the inverse matrix and the discount are introduced
here. -/
noncomputable def startTermination (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ) : Matrix S S ℝ :=
  startVisits p γ β * diagonal β

-- Entries of a product with a diagonal matrix in the middle.
private theorem mul_diagonal_mul_apply (W E : Matrix S S ℝ) (δ : S → ℝ) (x f : S) :
    (W * diagonal δ * E) x f = ∑ y, W x y * δ y * E y f := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]

-- The two matrices to invert have the same determinant.
private theorem det_start_eq (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ) :
    (1 - γ • diagonal (1 - β) * p).det = (1 - γ • p * diagonal (1 - β)).det := by
  rw [det_one_sub_mul_comm (γ • p) (diagonal (1 - β)), Matrix.mul_smul, Matrix.smul_mul]

-- The arrival model solves `K P° = γ p B`, where `K = 1 - γ p C`.
private theorem mul_arrivalTermination (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ)
    (h : IsUnit (1 - γ • p * diagonal (1 - β)).det) :
    (1 - γ • p * diagonal (1 - β)) * arrivalTermination p γ β = γ • p * diagonal β := by
  rw [arrivalTermination, arrivalVisits, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ h, Matrix.one_mul]

-- The start model solves `K̃ P̃ = B`, where `K̃ = 1 - γ C p`.
private theorem mul_startTermination (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ)
    (h : IsUnit (1 - γ • p * diagonal (1 - β)).det) :
    (1 - γ • diagonal (1 - β) * p) * startTermination p γ β = diagonal β := by
  rw [← det_start_eq] at h
  rw [startTermination, startVisits, ← Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.one_mul]

-- The arrival model is `γ p` times the start model.
private theorem arrivalTermination_eq_mul_start (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ)
    (h : IsUnit (1 - γ • p * diagonal (1 - β)).det) :
    arrivalTermination p γ β = γ • p * startTermination p γ β := by
  have h' := h
  rw [← det_start_eq] at h'
  have hcomm : (1 - γ • p * diagonal (1 - β)) * (γ • p) =
      (γ • p) * (1 - γ • diagonal (1 - β) * p) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc, smul_sub, smul_smul]
  have hpush : (1 - γ • p * diagonal (1 - β))⁻¹ * (γ • p) =
      (γ • p) * (1 - γ • diagonal (1 - β) * p)⁻¹ := by
    calc _ = (1 - γ • p * diagonal (1 - β))⁻¹ * (γ • p) *
          ((1 - γ • diagonal (1 - β) * p) * (1 - γ • diagonal (1 - β) * p)⁻¹) := by
          rw [mul_nonsing_inv _ h', Matrix.mul_one]
      _ = (1 - γ • p * diagonal (1 - β))⁻¹ *
          ((1 - γ • p * diagonal (1 - β)) * (γ • p)) * (1 - γ • diagonal (1 - β) * p)⁻¹ := by
          rw [hcomm]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.one_mul]
  rw [arrivalTermination, arrivalVisits, hpush, startTermination, startVisits, Matrix.mul_assoc]

-- The start model stops in its start state `x` with probability `β x`, and otherwise follows
-- the arrival model.
private theorem startTermination_eq (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ)
    (h : IsUnit (1 - γ • p * diagonal (1 - β)).det) :
    startTermination p γ β = diagonal β + diagonal (1 - β) * arrivalTermination p γ β := by
  have h1 := mul_startTermination p γ β h
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h1
  rw [h1, arrivalTermination_eq_mul_start p γ β h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

-- The exact difference of the arrival model at two termination functions.
private theorem arrivalTermination_sub (p : Matrix S S ℝ) (γ : ℝ) (β₁ β₀ : S → ℝ)
    (h₁ : IsUnit (1 - γ • p * diagonal (1 - β₁)).det)
    (h₀ : IsUnit (1 - γ • p * diagonal (1 - β₀)).det) :
    arrivalTermination p γ β₁ - arrivalTermination p γ β₀ =
      arrivalVisits p γ β₁ * diagonal (β₁ - β₀) * (1 - arrivalTermination p γ β₀) := by
  have hD : diagonal (1 - β₀) - diagonal (1 - β₁) = diagonal (β₁ - β₀) := by
    rw [diagonal_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply, Pi.one_apply]
    ring
  have hB : diagonal β₁ = diagonal β₀ + diagonal (β₁ - β₀) := by
    rw [diagonal_add]
    congr 1
    funext i
    simp only [Pi.sub_apply]
    ring
  have hK : 1 - γ • p * diagonal (1 - β₁) =
      (1 - γ • p * diagonal (1 - β₀)) + γ • p * diagonal (β₁ - β₀) := by
    rw [← hD, Matrix.mul_sub]
    abel
  have key : (1 - γ • p * diagonal (1 - β₁)) *
      (arrivalTermination p γ β₁ - arrivalTermination p γ β₀) =
      γ • p * diagonal (β₁ - β₀) * (1 - arrivalTermination p γ β₀) := by
    rw [Matrix.mul_sub, mul_arrivalTermination p γ β₁ h₁, hK, Matrix.add_mul,
      mul_arrivalTermination p γ β₀ h₀, hB, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
    abel
  calc _ = (1 - γ • p * diagonal (1 - β₁))⁻¹ * ((1 - γ • p * diagonal (1 - β₁)) *
        (arrivalTermination p γ β₁ - arrivalTermination p γ β₀)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ h₁, Matrix.one_mul]
    _ = _ := by rw [key, arrivalVisits]; simp only [Matrix.mul_assoc]

-- The exact difference of the start model at two termination functions.
private theorem startTermination_sub (p : Matrix S S ℝ) (γ : ℝ) (β₁ β₀ : S → ℝ)
    (h₁ : IsUnit (1 - γ • p * diagonal (1 - β₁)).det)
    (h₀ : IsUnit (1 - γ • p * diagonal (1 - β₀)).det) :
    startTermination p γ β₁ - startTermination p γ β₀ =
      startVisits p γ β₁ * diagonal (β₁ - β₀) * (1 - arrivalTermination p γ β₀) := by
  have hD : diagonal (1 - β₀) - diagonal (1 - β₁) = diagonal (β₁ - β₀) := by
    rw [diagonal_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply, Pi.one_apply]
    ring
  have hB : diagonal β₁ = diagonal β₀ + diagonal (β₁ - β₀) := by
    rw [diagonal_add]
    congr 1
    funext i
    simp only [Pi.sub_apply]
    ring
  have hK : 1 - γ • diagonal (1 - β₁) * p =
      (1 - γ • diagonal (1 - β₀) * p) + γ • diagonal (β₁ - β₀) * p := by
    rw [← hD, smul_sub, Matrix.sub_mul]
    abel
  have key : (1 - γ • diagonal (1 - β₁) * p) *
      (startTermination p γ β₁ - startTermination p γ β₀) =
      diagonal (β₁ - β₀) * (1 - arrivalTermination p γ β₀) := by
    rw [Matrix.mul_sub, mul_startTermination p γ β₁ h₁, hK, Matrix.add_mul,
      mul_startTermination p γ β₀ h₀, arrivalTermination_eq_mul_start p γ β₀ h₀, hB]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    abel
  have h₁' := h₁
  rw [← det_start_eq] at h₁'
  calc _ = (1 - γ • diagonal (1 - β₁) * p)⁻¹ * ((1 - γ • diagonal (1 - β₁) * p) *
        (startTermination p γ β₁ - startTermination p γ β₀)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ h₁', Matrix.one_mul]
    _ = _ := by rw [key, startVisits]; simp only [Matrix.mul_assoc]

-- If `1 - γ • p * diagonal (1 - β)` is invertible: the arrival model `P°` is the unique solution
-- of `P = γ p B + γ p C P`, the start model `P̃` solves `P̃ = B + γ C p P̃`, and `P° = γ p P̃` and
-- `P̃ = B + C P°`, where `B = diagonal β` and `C = diagonal (1 - β)`.
theorem termination_recursion (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ)
    (h : (1 - γ • p * diagonal (1 - β)).det ≠ 0) :
    arrivalTermination p γ β =
        γ • p * diagonal β + γ • p * diagonal (1 - β) * arrivalTermination p γ β ∧
      (∀ Q : Matrix S S ℝ, Q = γ • p * diagonal β + γ • p * diagonal (1 - β) * Q →
        Q = arrivalTermination p γ β) ∧
      startTermination p γ β = diagonal β + γ • diagonal (1 - β) * p * startTermination p γ β ∧
      arrivalTermination p γ β = γ • p * startTermination p γ β ∧
      startTermination p γ β = diagonal β + diagonal (1 - β) * arrivalTermination p γ β := by
  have hu : IsUnit (1 - γ • p * diagonal (1 - β)).det := isUnit_iff_ne_zero.2 h
  refine ⟨?_, fun Q hQ => ?_, ?_, arrivalTermination_eq_mul_start p γ β hu,
    startTermination_eq p γ β hu⟩
  · have h1 := mul_arrivalTermination p γ β hu
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h1
    exact h1
  · have h1 : (1 - γ • p * diagonal (1 - β)) * Q = γ • p * diagonal β := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]
      exact hQ
    calc Q = (1 - γ • p * diagonal (1 - β))⁻¹ * ((1 - γ • p * diagonal (1 - β)) * Q) := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = _ := by rw [h1, arrivalTermination, arrivalVisits, Matrix.mul_assoc]
  · have h1 := mul_startTermination p γ β hu
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h1
    exact h1

-- The recursion of the arrival model, entry by entry.
private theorem arrivalTermination_apply (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ)
    (h : (1 - γ • p * diagonal (1 - β)).det ≠ 0) (x f : S) :
    arrivalTermination p γ β x f =
      γ * p x f * β f + ∑ z, γ * p x z * (1 - β z) * arrivalTermination p γ β z f := by
  conv_lhs => rw [(termination_recursion p γ β h).1]
  rw [Matrix.add_apply, mul_diagonal_mul_apply]
  simp [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]

omit [DecidableEq S] in
-- If `u x = ∑ z, W x z * u z` on a set `Z`, where `W ≥ 0` vanishes from `Z` to its complement
-- and its rows on `Z` sum to at most `c < 1`, then `u` vanishes on `Z`: at a point of `Z` where
-- `|u|` is largest, `|u| ≤ c |u|`.
private theorem eq_zero_on_of_contract (Z : Finset S) (W : S → S → ℝ) (u : S → ℝ) (c : ℝ)
    (hc : c < 1) (hW0 : ∀ x z, 0 ≤ W x z) (hWZ : ∀ x ∈ Z, ∀ z ∉ Z, W x z = 0)
    (hWc : ∀ x ∈ Z, ∑ z, W x z ≤ c) (hu : ∀ x ∈ Z, u x = ∑ z, W x z * u z) :
    ∀ x ∈ Z, u x = 0 := by
  classical
  rcases Z.eq_empty_or_nonempty with hZ | hZ
  · simp [hZ]
  obtain ⟨x₀, hx₀, hmax⟩ := Z.exists_max_image (fun x => |u x|) hZ
  have hb : |u x₀| ≤ c * |u x₀| := by
    calc |u x₀| = |∑ z, W x₀ z * u z| := by rw [← hu x₀ hx₀]
      _ ≤ ∑ z, W x₀ z * |u z| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))
          rw [abs_mul, abs_of_nonneg (hW0 x₀ z)]
      _ ≤ ∑ z, W x₀ z * |u x₀| := sum_le_sum fun z _ => by
          by_cases hz : z ∈ Z
          · exact mul_le_mul_of_nonneg_left (hmax z hz) (hW0 x₀ z)
          · rw [hWZ x₀ hx₀ z hz, zero_mul, zero_mul]
      _ = (∑ z, W x₀ z) * |u x₀| := (sum_mul _ _ _).symm
      _ ≤ c * |u x₀| := mul_le_mul_of_nonneg_right (hWc x₀ hx₀) (abs_nonneg _)
  have h0 : |u x₀| ≤ 0 := by nlinarith [abs_nonneg (u x₀)]
  intro x hx
  exact abs_eq_zero.1 (le_antisymm ((hmax x hx).trans h0) (abs_nonneg _))

omit [DecidableEq S] in
-- If `u = v + W u` with `v ≥ 0`, `W ≥ 0` and rows of `W` summing to at most `c < 1`, then
-- `u ≥ 0`: at a point where `u` is smallest, `u ≥ c u`.
private theorem nonneg_of_contract (W : S → S → ℝ) (u v : S → ℝ) (c : ℝ) (hc : c < 1)
    (hW0 : ∀ x z, 0 ≤ W x z) (hWc : ∀ x, ∑ z, W x z ≤ c) (hv : ∀ x, 0 ≤ v x)
    (hu : ∀ x, u x = v x + ∑ z, W x z * u z) (x : S) : 0 ≤ u x := by
  obtain ⟨x₀, -, hmin⟩ := (univ : Finset S).exists_min_image u ⟨x, mem_univ x⟩
  by_contra hneg
  have h0 : u x₀ < 0 := lt_of_le_of_lt (hmin x (mem_univ x)) (not_le.1 hneg)
  have h1 : c * u x₀ ≤ u x₀ := by
    calc c * u x₀ ≤ (∑ z, W x₀ z) * u x₀ := mul_le_mul_of_nonpos_right (hWc x₀) h0.le
      _ = ∑ z, W x₀ z * u x₀ := sum_mul _ _ _
      _ ≤ ∑ z, W x₀ z * u z :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hmin z (mem_univ z)) (hW0 x₀ z)
      _ ≤ u x₀ := by rw [hu x₀]; linarith [hv x₀]
  nlinarith

omit [DecidableEq S] in
-- A bound `c < 1` on `γ * (1 - β y)` over all `y`, with `0 ≤ c`, and the resulting bound on the
-- row sums of `γ p C`.
private theorem exists_row_bound (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp1 : ∀ x, ∑ y, p x y ≤ 1) (hγ : 0 ≤ γ) (hβ1 : ∀ y, β y ≤ 1)
    (hlt : ∀ y, γ * (1 - β y) < 1) [Nonempty S] :
    ∃ c < 1, ∀ x, ∑ z, γ * p x z * (1 - β z) ≤ c := by
  obtain ⟨z₀, -, hz₀⟩ := (univ : Finset S).exists_max_image (fun y => γ * (1 - β y))
    univ_nonempty
  have hc0 : 0 ≤ γ * (1 - β z₀) := mul_nonneg hγ (sub_nonneg.2 (hβ1 z₀))
  refine ⟨γ * (1 - β z₀), hlt z₀, fun x => ?_⟩
  calc ∑ z, γ * p x z * (1 - β z) = ∑ z, p x z * (γ * (1 - β z)) :=
        sum_congr rfl fun z _ => by ring
    _ ≤ ∑ z, p x z * (γ * (1 - β z₀)) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hz₀ z (mem_univ z)) (hp0 x z)
    _ = (∑ z, p x z) * (γ * (1 - β z₀)) := (sum_mul _ _ _).symm
    _ ≤ 1 * (γ * (1 - β z₀)) := mul_le_mul_of_nonneg_right (hp1 x) hc0
    _ = γ * (1 - β z₀) := one_mul _

-- `1 - γ • p * diagonal (1 - β)` is invertible when `p ≥ 0` has row sums at most `1`, `0 ≤ γ`,
-- `β ≤ 1` and `γ * (1 - β y) < 1` for every `y`: for instance when `0 ≤ γ < 1` and
-- `0 ≤ β ≤ 1`, or when `0 ≤ γ ≤ 1` and `0 < β ≤ 1`.
theorem det_ne_zero_of_lt_one (p : Matrix S S ℝ) (γ : ℝ) (β : S → ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp1 : ∀ x, ∑ y, p x y ≤ 1) (hγ : 0 ≤ γ) (hβ1 : ∀ y, β y ≤ 1)
    (hlt : ∀ y, γ * (1 - β y) < 1) : (1 - γ • p * diagonal (1 - β)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  apply hv0
  rcases isEmpty_or_nonempty S with hS | hS
  · funext x
    exact (IsEmpty.false x).elim
  obtain ⟨c, hc, hrow⟩ := exists_row_bound p γ β hp0 hp1 hγ hβ1 hlt
  have hrec : ∀ x, v x = ∑ z, γ * p x z * (1 - β z) * v z := by
    intro x
    have h1 := congrFun hv x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h1
    rw [h1]
    simp only [mulVec, dotProduct, Matrix.mul_diagonal, Matrix.smul_apply, Pi.sub_apply,
      Pi.one_apply, smul_eq_mul]
  funext x
  exact eq_zero_on_of_contract univ (fun x z => γ * p x z * (1 - β z)) v c hc
    (fun x z => mul_nonneg (mul_nonneg hγ (hp0 x z)) (sub_nonneg.2 (hβ1 z)))
    (fun x _ z hz => (hz (mem_univ z)).elim) (fun x _ => hrow x) (fun x _ => hrec x) x
    (mem_univ x)

-- With `γ = 1` and `p` stochastic, every row of the arrival model sums to `1` when it is
-- defined: the row sums `r` satisfy the same recursion as the constant `1`.
theorem sum_arrivalTermination (p : Matrix S S ℝ) (hp1 : ∀ x, ∑ y, p x y = 1) (β : S → ℝ)
    (h : (1 - (1 : ℝ) • p * diagonal (1 - β)).det ≠ 0) (x : S) :
    ∑ f, arrivalTermination p 1 β x f = 1 := by
  set r : S → ℝ := fun x => ∑ f, arrivalTermination p 1 β x f - 1 with hr
  have hrz : (1 - (1 : ℝ) • p * diagonal (1 - β)) *ᵥ r = 0 := by
    funext x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    have h1 : ∑ f, arrivalTermination p 1 β x f = ∑ f, p x f * β f +
        ∑ z, p x z * (1 - β z) * ∑ f, arrivalTermination p 1 β z f := by
      simp only [arrivalTermination_apply p 1 β h x, one_mul, sum_add_distrib, mul_sum]
      rw [sum_comm]
    have h2 : ∑ f, p x f * β f + ∑ z, p x z * (1 - β z) = 1 := by
      rw [← sum_add_distrib]
      calc _ = ∑ z, p x z := sum_congr rfl fun z _ => by ring
        _ = 1 := hp1 x
    have h3 : (((1 : ℝ) • p * diagonal (1 - β)) *ᵥ r) x =
        ∑ z, p x z * (1 - β z) * ∑ f, arrivalTermination p 1 β z f -
          ∑ z, p x z * (1 - β z) := by
      simp only [mulVec, dotProduct, one_smul, Matrix.mul_diagonal, Pi.sub_apply, Pi.one_apply,
        hr, mul_sub, mul_one, sum_sub_distrib]
    rw [h3]
    simp only [hr]
    linarith
  have := congrFun (eq_zero_of_mulVec_eq_zero h hrz) x
  simp only [hr, Pi.zero_apply] at this
  linarith

-- A matrix-valued function whose difference from its value at `θ` is `W t` times the diagonal
-- of the increments of `β`, times a fixed matrix, has entries with the expected derivatives,
-- when `W` is continuous at `θ`: the slope is `W t` times the slopes of `β`.
private theorem hasDerivAt_of_sub_eq {P W : ℝ → Matrix S S ℝ} {β : ℝ → S → ℝ} {β' : S → ℝ}
    {θ : ℝ} (E : Matrix S S ℝ) (hβ : ∀ y, HasDerivAt (fun t => β t y) (β' y) θ)
    (hW : ∀ x y, ContinuousAt (fun t => W t x y) θ)
    (hsub : ∀ᶠ t in 𝓝 θ, P t - P θ = W t * diagonal (β t - β θ) * E) (x f : S) :
    HasDerivAt (fun t => P t x f) (∑ y, W θ x y * β' y * E y f) θ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun t => ∑ y, W t x y * slope (fun t => β t y) θ t * E y f) (𝓝[≠] θ)
      (𝓝 (∑ y, W θ x y * β' y * E y f)) :=
    tendsto_finsetSum _ fun y _ =>
      (((hW x y).tendsto.mono_left nhdsWithin_le_nhds).mul
        (hasDerivAt_iff_tendsto_slope.1 (hβ y))).mul_const _
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hsub] with t ht
  have h1 := congrFun (congrFun ht x) f
  rw [Matrix.sub_apply, mul_diagonal_mul_apply] at h1
  rw [slope_def_field, h1, Finset.sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [slope_def_field]
  simp only [Pi.sub_apply]
  ring

-- The entries of the inverse of a matrix-valued function whose entries are continuous at `θ`
-- are continuous at `θ` when the matrix at `θ` is invertible.
private theorem continuousAt_inv_apply {K : ℝ → Matrix S S ℝ} {θ : ℝ}
    (hK : ∀ x y, ContinuousAt (fun t => K t x y) θ) (hdet : (K θ).det ≠ 0) (x y : S) :
    ContinuousAt (fun t => (K t)⁻¹ x y) θ := by
  have hKc : ContinuousAt K θ := continuousAt_pi.2 fun x => continuousAt_pi.2 fun y => hK x y
  have hinv : ContinuousAt (fun t => (K t)⁻¹) θ :=
    (continuousAt_matrix_inv (K θ) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet)).comp hKc
  exact (continuous_id.matrix_elem x y).continuousAt.comp hinv

-- The determinant of a matrix-valued function with entries continuous at `θ` and an invertible
-- value at `θ` is nonzero near `θ`.
private theorem eventually_det_ne_zero {K : ℝ → Matrix S S ℝ} {θ : ℝ}
    (hK : ∀ x y, ContinuousAt (fun t => K t x y) θ) (hdet : (K θ).det ≠ 0) :
    ∀ᶠ t in 𝓝 θ, (K t).det ≠ 0 := by
  have hKc : ContinuousAt K θ := continuousAt_pi.2 fun x => continuousAt_pi.2 fun y => hK x y
  exact (continuous_id.matrix_det.continuousAt.comp hKc).eventually_ne hdet

/-- **The derivative of an option's final-state probabilities with respect to its termination
probabilities.** Let $S$ be a finite set, $p$ a real $S \times S$ matrix (for an option, the
transition probabilities of the chain it follows), $\gamma$ a real number, and $\beta_\theta(y)$
termination probabilities that depend on a real parameter $\theta$ and are differentiable at
$\theta$, with derivatives $\beta'(y)$. Write $B = \operatorname{diag} \beta_\theta$ and
$C = \operatorname{diag}(1 - \beta_\theta)$, and assume that $I - \gamma p C$ is invertible at
$\theta$. With termination on arrival, the final-state probabilities are
$P^\circ = V B$ with $V = (I - \gamma p C)^{-1} \gamma p$, the solution of
$P^\circ = \gamma p B + \gamma p C P^\circ$; if the option may also stop in its start state, they
are $\tilde P = U B$ with $U = (I - \gamma C p)^{-1}$, the solution of
$\tilde P = B + \gamma C p \tilde P$. Then for all states $x$ and $f$, at $\theta$:

1. $\frac{d}{d\theta} P^\circ(x, f) = \sum_y V(x, y) \, \beta'(y) \, (1_{y = f} - P^\circ(y, f))$;
2. $\frac{d}{d\theta} \tilde P(x, f) = \sum_y U(x, y) \, \beta'(y) \, (1_{y = f} - P^\circ(y, f))$;
3. if $\beta_\theta(y) \ne 0$ for every $y$, the derivative in 1 is
   $\sum_y P^\circ(x, y) \, \frac{\beta'(y)}{\beta_\theta(y)} \, (1_{y = f} - P^\circ(y, f))$;
4. if moreover $\beta_\theta(y) \ne 1$ for every $y$, the derivative in 2 is
   $\sum_y \tilde P(x, y) \, \frac{\beta'(y)}{\beta_\theta(y)} \,
   \frac{1_{y = f} - \tilde P(y, f)}{1 - \beta_\theta(y)}$.

For a nonnegative $p$ with row sums at most $1$, $I - \gamma p C$ is invertible when
$0 \le \gamma < 1$ and $0 \le \beta_\theta \le 1$, or when $0 \le \gamma \le 1$ and
$0 < \beta_\theta \le 1$; the theorem itself needs no sign condition on $p$, $\gamma$ or $\beta$.
The source recalls both models and works with the second one, with $\gamma = 1$. For termination on
arrival the factor $1 / (1 - \beta_\theta(y))$ disappears, as item 3 shows.

Source: [A. Harutyunyan, W. Dabney, D. Borsa, N. Heess, R. Munos and D. Precup, *The Termination
Critic*, arXiv:1902.09996, 2019][harutyunyan2019termination] (read: Sections 2 and 3, Section 4.2
and the appendix), Theorem 1, which is item 4 with $\gamma = 1$. Derived here: items 1 to 3, item 4
for every $\gamma$, and the proofs by exact differences. -/
theorem hasDerivAt_termination (p : Matrix S S ℝ) (γ : ℝ) (β : ℝ → S → ℝ) (β' : S → ℝ)
    (θ : ℝ) (hβ : ∀ y, HasDerivAt (fun t => β t y) (β' y) θ)
    (hdet : (1 - γ • p * diagonal (1 - β θ)).det ≠ 0) (x f : S) :
    HasDerivAt (fun t => arrivalTermination p γ (β t) x f)
      (∑ y, arrivalVisits p γ (β θ) x y * β' y *
        ((if y = f then 1 else 0) - arrivalTermination p γ (β θ) y f)) θ ∧
    HasDerivAt (fun t => startTermination p γ (β t) x f)
      (∑ y, startVisits p γ (β θ) x y * β' y *
        ((if y = f then 1 else 0) - arrivalTermination p γ (β θ) y f)) θ ∧
    ((∀ y, β θ y ≠ 0) → HasDerivAt (fun t => arrivalTermination p γ (β t) x f)
      (∑ y, arrivalTermination p γ (β θ) x y * (β' y / β θ y) *
        ((if y = f then 1 else 0) - arrivalTermination p γ (β θ) y f)) θ) ∧
    ((∀ y, β θ y ≠ 0 ∧ β θ y ≠ 1) → HasDerivAt (fun t => startTermination p γ (β t) x f)
      (∑ y, startTermination p γ (β θ) x y * (β' y / β θ y) *
        ((if y = f then 1 else 0) - startTermination p γ (β θ) y f) / (1 - β θ y)) θ) := by
  -- Continuity at `θ` of the entries of the two matrices to invert.
  have hK : ∀ x y,
      ContinuousAt (fun t => (1 - γ • p * diagonal (1 - β t) : Matrix S S ℝ) x y) θ := by
    intro x y
    simp only [Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      Pi.sub_apply, Pi.one_apply, smul_eq_mul]
    have hc := (hβ y).continuousAt
    fun_prop
  have hK' : ∀ x y,
      ContinuousAt (fun t => (1 - γ • diagonal (1 - β t) * p : Matrix S S ℝ) x y) θ := by
    intro x y
    simp only [Matrix.sub_apply, Matrix.smul_mul, Matrix.diagonal_mul, Matrix.smul_apply,
      Pi.sub_apply, Pi.one_apply, smul_eq_mul]
    have hc := (hβ x).continuousAt
    fun_prop
  have hdet' : (1 - γ • diagonal (1 - β θ) * p).det ≠ 0 := by rwa [det_start_eq]
  have hev := eventually_det_ne_zero hK hdet
  have hθ : IsUnit (1 - γ • p * diagonal (1 - β θ)).det := isUnit_iff_ne_zero.2 hdet
  -- The derivatives with visits.
  have ha : HasDerivAt (fun t => arrivalTermination p γ (β t) x f)
      (∑ y, arrivalVisits p γ (β θ) x y * β' y *
        ((if y = f then 1 else 0) - arrivalTermination p γ (β θ) y f)) θ := by
    have hW : ∀ x y, ContinuousAt (fun t => arrivalVisits p γ (β t) x y) θ := by
      intro x y
      simp only [arrivalVisits, Matrix.mul_apply]
      exact tendsto_finsetSum _ fun z _ =>
        (continuousAt_inv_apply hK hdet x z).mul continuousAt_const
    have h := hasDerivAt_of_sub_eq (P := fun t => arrivalTermination p γ (β t))
      (1 - arrivalTermination p γ (β θ)) hβ hW (by
        filter_upwards [hev] with t ht
        exact arrivalTermination_sub p γ (β t) (β θ) (isUnit_iff_ne_zero.2 ht) hθ) x f
    simpa [Matrix.sub_apply, Matrix.one_apply] using h
  have hs : HasDerivAt (fun t => startTermination p γ (β t) x f)
      (∑ y, startVisits p γ (β θ) x y * β' y *
        ((if y = f then 1 else 0) - arrivalTermination p γ (β θ) y f)) θ := by
    have hW : ∀ x y, ContinuousAt (fun t => startVisits p γ (β t) x y) θ :=
      continuousAt_inv_apply hK' hdet'
    have h := hasDerivAt_of_sub_eq (P := fun t => startTermination p γ (β t))
      (1 - arrivalTermination p γ (β θ)) hβ hW (by
        filter_upwards [hev] with t ht
        exact startTermination_sub p γ (β t) (β θ) (isUnit_iff_ne_zero.2 ht) hθ) x f
    simpa [Matrix.sub_apply, Matrix.one_apply] using h
  refine ⟨ha, hs, fun h0 => ha.congr_deriv (sum_congr rfl fun y _ => ?_),
    fun h01 => hs.congr_deriv (sum_congr rfl fun y _ => ?_)⟩
  · have hP : arrivalTermination p γ (β θ) x y = arrivalVisits p γ (β θ) x y * β θ y := by
      simp [arrivalTermination, Matrix.mul_diagonal]
    rw [hP]
    field_simp [h0 y]
  · obtain ⟨hy0, hy1⟩ := h01 y
    have hP : startTermination p γ (β θ) x y = startVisits p γ (β θ) x y * β θ y := by
      simp [startTermination, Matrix.mul_diagonal]
    have hrel := congrFun (congrFun (startTermination_eq p γ (β θ) hθ) y) f
    have h1 : (1 : ℝ) - β θ y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
    rw [hP, hrel]
    simp only [Matrix.add_apply, diagonal_apply, Matrix.diagonal_mul, Pi.sub_apply,
      Pi.one_apply]
    split_ifs with hyf
    · subst hyf
      field_simp
      ring
    · field_simp
      ring

-- With `γ = 1`, `p` stochastic and `0 < β ≤ 1`, the arrival model is nonnegative, by the
-- minimum principle for its recursion.
private theorem arrivalTermination_nonneg (p : Matrix S S ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp1 : ∀ x, ∑ y, p x y = 1) (b : S → ℝ) (hb0 : ∀ y, 0 < b y) (hb1 : ∀ y, b y ≤ 1)
    (x f : S) : 0 ≤ arrivalTermination p 1 b x f := by
  have hlt : ∀ y, (1 : ℝ) * (1 - b y) < 1 := fun y => by linarith [hb0 y]
  have hdet := det_ne_zero_of_lt_one p 1 b hp0 (fun x => (hp1 x).le) zero_le_one hb1 hlt
  have : Nonempty S := ⟨x⟩
  obtain ⟨c, hc, hrow⟩ := exists_row_bound p 1 b hp0 (fun x => (hp1 x).le) zero_le_one hb1 hlt
  exact nonneg_of_contract (fun x z => 1 * p x z * (1 - b z))
    (fun x => arrivalTermination p 1 b x f) (fun x => 1 * p x f * b f) c hc
    (fun x z => mul_nonneg (mul_nonneg zero_le_one (hp0 x z)) (sub_nonneg.2 (hb1 z))) hrow
    (fun x => mul_nonneg (mul_nonneg zero_le_one (hp0 x f)) (hb0 f).le)
    (fun x => arrivalTermination_apply p 1 b hdet x f) x

-- With `0 < β < 1`, if the arrival model gives mass `0` to `f` from `x`, then `p` cannot go
-- from `x` to `f`, and every state `p` can go to from `x` gives mass `0` to `f`.
private theorem arrivalTermination_closed (p : Matrix S S ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp1 : ∀ x, ∑ y, p x y = 1) (b : S → ℝ) (hb0 : ∀ y, 0 < b y) (hb1 : ∀ y, b y < 1)
    (x f : S) (h : arrivalTermination p 1 b x f = 0) :
    p x f = 0 ∧ ∀ z, p x z ≠ 0 → arrivalTermination p 1 b z f = 0 := by
  have hlt : ∀ y, (1 : ℝ) * (1 - b y) < 1 := fun y => by linarith [hb0 y]
  have hdet := det_ne_zero_of_lt_one p 1 b hp0 (fun x => (hp1 x).le) zero_le_one
    (fun y => (hb1 y).le) hlt
  have hP0 := arrivalTermination_nonneg p hp0 hp1 b hb0 (fun y => (hb1 y).le)
  have hrec := arrivalTermination_apply p 1 b hdet x f
  rw [h] at hrec
  have hterm : ∀ z, 0 ≤ 1 * p x z * (1 - b z) * arrivalTermination p 1 b z f := fun z =>
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (hp0 x z)) (sub_nonneg.2 (hb1 z).le))
      (hP0 z f)
  have h1 := (add_eq_zero_iff_of_nonneg
    (mul_nonneg (mul_nonneg zero_le_one (hp0 x f)) (hb0 f).le)
    (sum_nonneg fun z _ => hterm z)).1 hrec.symm
  refine ⟨?_, fun z hz => ?_⟩
  · rcases mul_eq_zero.1 h1.1 with h2 | h2
    · simpa using h2
    · exact absurd h2 (hb0 f).ne'
  · have h2 := (sum_eq_zero_iff_of_nonneg fun z _ => hterm z).1 h1.2 z (mem_univ z)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (by simpa using h4) hz
      · exact absurd h4 (sub_ne_zero.2 (hb1 z).ne')
    · exact h3

-- With `0 < β ≤ 1`, on a set `Z` that `p` cannot leave and from which `p` cannot go to `g`, the
-- arrival model gives mass `0` to `g`.
private theorem arrivalTermination_vanish (p : Matrix S S ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp1 : ∀ x, ∑ y, p x y = 1) (b : S → ℝ) (hb0 : ∀ y, 0 < b y) (hb1 : ∀ y, b y ≤ 1)
    (Z : Finset S) (g : S) (hZ : ∀ x ∈ Z, ∀ z, p x z ≠ 0 → z ∈ Z) (hg : ∀ x ∈ Z, p x g = 0) :
    ∀ x ∈ Z, arrivalTermination p 1 b x g = 0 := by
  rcases isEmpty_or_nonempty S with hS | hS
  · intro x
    exact (IsEmpty.false x).elim
  have hlt : ∀ y, (1 : ℝ) * (1 - b y) < 1 := fun y => by linarith [hb0 y]
  have hdet := det_ne_zero_of_lt_one p 1 b hp0 (fun x => (hp1 x).le) zero_le_one hb1 hlt
  obtain ⟨c, hc, hrow⟩ := exists_row_bound p 1 b hp0 (fun x => (hp1 x).le) zero_le_one hb1 hlt
  refine eq_zero_on_of_contract Z (fun x z => 1 * p x z * (1 - b z))
    (fun x => arrivalTermination p 1 b x g) c hc
    (fun x z => mul_nonneg (mul_nonneg zero_le_one (hp0 x z)) (sub_nonneg.2 (hb1 z)))
    (fun x hx z hz => ?_) (fun x _ => hrow x) (fun x hx => ?_)
  · have : p x z = 0 := by
      by_contra hne
      exact hz (hZ x hx z hne)
    simp [this]
  · rw [arrivalTermination_apply p 1 b hdet x g, hg x hx]
    simp

omit [DecidableEq S] in
-- The derivative of the entropy `-∑ f, m f * log (m f)` of the mixture `m = ∑ x, d x * Q x` of
-- the rows of a matrix `Q`, when the rows of the derivative `Q'` sum to `0` and every state of
-- mass `0` keeps mass `0` near `θ`.
private theorem hasDerivAt_entropy {Q : ℝ → Matrix S S ℝ} {Q' : Matrix S S ℝ} {θ : ℝ}
    (d : S → ℝ) (m : ℝ → S → ℝ) (hm : ∀ t f, m t f = ∑ x, d x * Q t x f)
    (hQ : ∀ x f, HasDerivAt (fun t => Q t x f) (Q' x f) θ) (hsum : ∀ x, ∑ f, Q' x f = 0)
    (hzero : ∀ f, m θ f = 0 → ∀ᶠ t in 𝓝 θ, m t f = 0) :
    HasDerivAt (fun t => -∑ f, m t f * Real.log (m t f))
      (-∑ f, (∑ x, d x * Q' x f) * Real.log (m θ f)) θ := by
  have hmd : ∀ f, HasDerivAt (fun t => m t f) (∑ x, d x * Q' x f) θ := by
    intro f
    have hfun : (fun t => m t f) = fun t => ∑ x, d x * Q t x f := funext fun t => hm t f
    rw [hfun]
    exact HasDerivAt.fun_sum fun x _ => (hQ x f).const_mul (d x)
  have hJf : ∀ f, HasDerivAt (fun t => m t f * Real.log (m t f))
      ((∑ x, d x * Q' x f) * Real.log (m θ f) + ∑ x, d x * Q' x f) θ := by
    intro f
    by_cases hf : m θ f = 0
    · have hd0 : ∑ x, d x * Q' x f = 0 :=
        (hmd f).unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq (hzero f hf))
      rw [hd0, zero_mul, add_zero]
      refine (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hzero f hf] with t ht
      simp [ht]
    · have h1 := (hmd f).mul ((hmd f).log hf)
      convert h1 using 1
      field_simp
  have hsum' : ∑ f, ∑ x, d x * Q' x f = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun x _ => by rw [← mul_sum, hsum x, mul_zero]
  have h := (HasDerivAt.fun_sum fun f (_ : f ∈ univ) => hJf f).neg
  convert h using 1
  rw [sum_add_distrib, hsum', add_zero]

-- A sum over final states of derivatives of the form above against a function `g`.
private theorem sum_deriv_mul (d : S → ℝ) (W E : Matrix S S ℝ) (β' g : S → ℝ) :
    ∑ f, (∑ x, d x * ∑ y, W x y * β' y * ((if y = f then 1 else 0) - E y f)) * g f =
      ∑ y, (∑ x, d x * W x y) * β' y * (g y - ∑ f, E y f * g f) := by
  calc _ = ∑ f, ∑ x, ∑ y, d x * W x y * β' y * (((if y = f then 1 else 0) - E y f) * g f) := by
        refine sum_congr rfl fun f _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun y _ => by ring
    _ = ∑ y, ∑ x, ∑ f, d x * W x y * β' y * (((if y = f then 1 else 0) - E y f) * g f) := by
        rw [sum_comm]
        refine (sum_congr rfl fun x _ => sum_comm).trans ?_
        exact sum_comm
    _ = _ := by
        refine sum_congr rfl fun y _ => ?_
        have hg : ∑ f, ((if y = f then 1 else 0) - E y f) * g f = g y - ∑ f, E y f * g f := by
          simp [sub_mul, sum_sub_distrib]
        simp only [← mul_sum, hg, sum_mul]

omit [DecidableEq S] in
-- The second term in expanded form has mean zero: if the rows of `Q` sum to `1`, `m` mixes the
-- rows of `Q` with weights `d`, and `Q y f = 0` whenever `m y ≠ 0` and `m f = 0`, then the sum
-- over the start states vanishes. Quotients by `0` are `0`.
private theorem sum_second_term (d : S → ℝ) (Q : Matrix S S ℝ) (m : S → ℝ)
    (hm : ∀ f, m f = ∑ x, d x * Q x f) (hrow : ∀ y, ∑ f, Q y f = 1) (y : S)
    (htrans : ∀ f, m y ≠ 0 → m f = 0 → Q y f = 0) :
    ∑ x, d x * (Q x y - ∑ f, Q y f * Q x f * m y / m f) = 0 := by
  have hinner : ∀ f, ∑ x, d x * (Q y f * Q x f * m y / m f) = Q y f * m y / m f * m f := by
    intro f
    calc _ = Q y f * m y / m f * ∑ x, d x * Q x f := by
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ = _ := by rw [← hm f]
  have hsplit : ∑ x, d x * (Q x y - ∑ f, Q y f * Q x f * m y / m f) =
      m y - ∑ f, Q y f * m y / m f * m f := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    rw [← hm y, sum_comm]
    congr 1
    exact sum_congr rfl fun f _ => hinner f
  rw [hsplit]
  by_cases hy : m y = 0
  · simp [hy]
  · have hterm : ∀ f, Q y f * m y / m f * m f = Q y f * m y := by
      intro f
      by_cases hf : m f = 0
      · rw [htrans f hy hf]
        simp
      · field_simp
    simp only [hterm, ← sum_mul, hrow y, one_mul, sub_self]

/-- **The derivative of the entropy of an option's final state.** Let $S$ be a finite set, $p$ a
stochastic $S \times S$ matrix, $\beta_\theta(y)$ termination probabilities differentiable at
$\theta$ with derivatives $\beta'(y)$ and $0 < \beta_\theta(y) < 1$ for every $y$, and $d(x) \ge 0$
weights on the start states. Write $B = \operatorname{diag} \beta_\theta$ and
$C = \operatorname{diag}(1 - \beta_\theta)$. Without discount, the probability that an option
started in $x$ stops in $f$ is $P^\circ(x, f)$ with termination on arrival, the solution of
$P^\circ = p B + p C P^\circ$, and $\tilde P(x, f)$ if the option may also stop in its start state,
the solution of $\tilde P = B + C p \tilde P$; the rows of both sum to $1$. Let
$m(f) = \sum_x d(x) P^\circ(x, f)$ and $\tilde m(f) = \sum_x d(x) \tilde P(x, f)$ be the laws of
the final state, and $J = -\sum_f m(f) \log m(f)$ and
$\tilde J = -\sum_f \tilde m(f) \log \tilde m(f)$ their entropies, with $0 \log 0 = 0$. Then at
$\theta$:

1. $\frac{dJ}{d\theta} = -\sum_y m(y) \, \frac{\beta'(y)}{\beta_\theta(y)}
   \bigl(\log m(y) - \sum_f P^\circ(y, f) \log m(f)\bigr)$;
2. $\frac{d\tilde J}{d\theta} = -\sum_y \tilde m(y) \,
   \frac{\beta'(y)}{\beta_\theta(y) (1 - \beta_\theta(y))}
   \bigl(\log \tilde m(y) - \sum_f \tilde P(y, f) \log \tilde m(f)\bigr)$;
3. for every state $y$, $\sum_x d(x) \bigl(\tilde P(x, y) - \sum_f \tilde P(y, f) \tilde P(x, f)
   \frac{\tilde m(y)}{\tilde m(f)}\bigr) = 0$, where a quotient by $0$ counts as $0$;
4. for every state $y$, $\sum_x d(x) \bigl(P^\circ(x, y) - \sum_f P^\circ(y, f) P^\circ(x, f)
   \frac{m(y)}{m(f)}\bigr) = 0$, with the same convention.

Final states of mass $0$ are allowed: they keep mass $0$ near $\theta$. The source works with the
second model, with $\gamma = 1$, and writes the gradient of $\tilde J$ as a sum of two terms, the
first of which is item 2. In expanded form, as in item 3, the second term has mean zero over the
start states, so the gradient is the first term alone. The source writes the second term as a
quotient by $\tilde P(x, y)$, where $x$ is the start state, and samples $y$ along trajectories
that start in $x$; sampling leaves out the terms with $\tilde P(x, y) = 0$, so the estimate with
both terms has the right mean when every state $y$ with $\tilde m(y) > 0$ can be reached from every
start state $x$ with $d(x) > 0$, and not in general.

Source: [A. Harutyunyan, W. Dabney, D. Borsa, N. Heess, R. Munos and D. Precup, *The Termination
Critic*, arXiv:1902.09996, 2019][harutyunyan2019termination] (read: Sections 2 and 3, Section 4.2
and the appendix), Theorem 2, whose first term is item 2. Derived here: items 1, 3 and 4, the remark
on sampling, and the proofs. -/
theorem hasDerivAt_final_entropy (p : Matrix S S ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp1 : ∀ x, ∑ y, p x y = 1) (β : ℝ → S → ℝ) (β' : S → ℝ) (θ : ℝ)
    (hβ : ∀ y, HasDerivAt (fun t => β t y) (β' y) θ) (hβ0 : ∀ y, 0 < β θ y)
    (hβ1 : ∀ y, β θ y < 1) (d : S → ℝ) (hd : ∀ x, 0 ≤ d x) (m n : ℝ → S → ℝ)
    (hm : ∀ t f, m t f = ∑ x, d x * arrivalTermination p 1 (β t) x f)
    (hn : ∀ t f, n t f = ∑ x, d x * startTermination p 1 (β t) x f) :
    HasDerivAt (fun t => -∑ f, m t f * Real.log (m t f))
      (-∑ y, m θ y * (β' y / β θ y) *
        (Real.log (m θ y) - ∑ f, arrivalTermination p 1 (β θ) y f * Real.log (m θ f))) θ ∧
    HasDerivAt (fun t => -∑ f, n t f * Real.log (n t f))
      (-∑ y, n θ y * (β' y / (β θ y * (1 - β θ y))) *
        (Real.log (n θ y) - ∑ f, startTermination p 1 (β θ) y f * Real.log (n θ f))) θ ∧
    (∀ y, ∑ x, d x * (startTermination p 1 (β θ) x y -
      ∑ f, startTermination p 1 (β θ) y f * startTermination p 1 (β θ) x f * n θ y /
        n θ f) = 0) ∧
    ∀ y, ∑ x, d x * (arrivalTermination p 1 (β θ) x y -
      ∑ f, arrivalTermination p 1 (β θ) y f * arrivalTermination p 1 (β θ) x f * m θ y /
        m θ f) = 0 := by
  have hdet : ∀ b : S → ℝ, (∀ y, 0 < b y) → (∀ y, b y ≤ 1) →
      (1 - (1 : ℝ) • p * diagonal (1 - b)).det ≠ 0 := fun b hb0 hb1 =>
    det_ne_zero_of_lt_one p 1 b hp0 (fun x => (hp1 x).le) zero_le_one hb1
      (fun y => by linarith [hb0 y])
  have hdetθ := hdet (β θ) hβ0 fun y => (hβ1 y).le
  have hT := hasDerivAt_termination p 1 β β' θ hβ hdetθ
  have hrows := sum_arrivalTermination p hp1 (β θ) hdetθ
  have hP0 := arrivalTermination_nonneg p hp0 hp1 (β θ) hβ0 fun y => (hβ1 y).le
  -- Near `θ`, the termination probabilities stay in `(0, 1)`.
  have hnear : ∀ᶠ t in 𝓝 θ, ∀ y, 0 < β t y ∧ β t y < 1 :=
    Filter.eventually_all.2 fun y =>
      (hβ y).continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨hβ0 y, hβ1 y⟩)
  -- A final state of mass `0` from every start state of positive weight keeps mass `0`.
  have hkeep : ∀ f, (∀ x, d x ≠ 0 → arrivalTermination p 1 (β θ) x f = 0) →
      ∀ᶠ t in 𝓝 θ, ∀ x, d x ≠ 0 → arrivalTermination p 1 (β t) x f = 0 := by
    intro f hf
    let Z := univ.filter fun x => arrivalTermination p 1 (β θ) x f = 0
    have hcl : ∀ x ∈ Z, p x f = 0 ∧ ∀ z, p x z ≠ 0 → z ∈ Z := fun x hx => by
      have h := arrivalTermination_closed p hp0 hp1 (β θ) hβ0 hβ1 x f (mem_filter.1 hx).2
      exact ⟨h.1, fun z hz => mem_filter.2 ⟨mem_univ z, h.2 z hz⟩⟩
    filter_upwards [hnear] with t ht x hx
    exact arrivalTermination_vanish p hp0 hp1 (β t) (fun y => (ht y).1) (fun y => (ht y).2.le)
      Z f (fun x hx => (hcl x hx).2) (fun x hx => (hcl x hx).1) x
      (mem_filter.2 ⟨mem_univ x, hf x hx⟩)
  -- Masses `0` under `m` come from every start state of positive weight.
  have hsupp : ∀ (Q : S → S → ℝ) (f : S), (∀ x, 0 ≤ Q x f) → ∑ x, d x * Q x f = 0 →
      ∀ x, d x ≠ 0 → Q x f = 0 := by
    intro Q f hQ0 h x hx
    have := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hd x) (hQ0 x)).1 h x (mem_univ x)
    exact (mul_eq_zero.1 this).resolve_left hx
  have hrel : ∀ b : S → ℝ, (1 - (1 : ℝ) • p * diagonal (1 - b)).det ≠ 0 → ∀ x f,
      startTermination p 1 b x f =
        (if x = f then b x else 0) + (1 - b x) * arrivalTermination p 1 b x f := by
    intro b hb x f
    rw [(termination_recursion p 1 b hb).2.2.2.2]
    simp [Matrix.add_apply, diagonal_apply, Matrix.diagonal_mul]
  -- Rows of both derivatives sum to `0`.
  have hrow0 : ∀ (W : Matrix S S ℝ) (x : S), ∑ f, ∑ y, W x y * β' y *
      ((if y = f then 1 else 0) - arrivalTermination p 1 (β θ) y f) = 0 := by
    intro W x
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    rw [← mul_sum, sum_sub_distrib, hrows y]
    simp
  -- The arrival model.
  have hA := hasDerivAt_entropy (Q := fun t => arrivalTermination p 1 (β t)) d m hm
    (fun x f => (hT x f).1) (hrow0 _) (fun f hf => by
      have h0 := hsupp (fun x f => arrivalTermination p 1 (β θ) x f) f (fun x => hP0 x f)
        (by rw [← hm]; exact hf)
      filter_upwards [hkeep f h0] with t ht
      rw [hm]
      exact sum_eq_zero fun x _ => by by_cases hx : d x = 0 <;> simp [hx, ht x])
  -- The start model.
  have hS0 : ∀ x f, 0 ≤ startTermination p 1 (β θ) x f := by
    intro x f
    rw [hrel (β θ) hdetθ]
    refine add_nonneg ?_ (mul_nonneg (sub_nonneg.2 (hβ1 x).le) (hP0 x f))
    split_ifs
    · exact (hβ0 x).le
    · exact le_rfl
  -- If the start model gives `f` mass `0` from `x`, then `x ≠ f` and the arrival model gives `f`
  -- mass `0` from `x`.
  have hSzero : ∀ x f, startTermination p 1 (β θ) x f = 0 →
      x ≠ f ∧ arrivalTermination p 1 (β θ) x f = 0 := by
    intro x f h2
    rw [hrel (β θ) hdetθ] at h2
    have hb : 0 ≤ (if x = f then β θ x else 0) := by
      split_ifs
      · exact (hβ0 x).le
      · exact le_rfl
    have h3 := (add_eq_zero_iff_of_nonneg hb
      (mul_nonneg (sub_nonneg.2 (hβ1 x).le) (hP0 x f))).1 h2
    refine ⟨fun hxf => ?_, ?_⟩
    · simp only [hxf, ↓reduceIte] at h3
      exact (hβ0 f).ne' h3.1
    · exact (mul_eq_zero.1 h3.2).resolve_left (sub_ne_zero.2 (hβ1 x).ne')
  have hB := hasDerivAt_entropy (Q := fun t => startTermination p 1 (β t)) d n hn
    (fun x f => (hT x f).2.1) (hrow0 _) (fun f hf => by
      have h0 := hsupp (fun x f => startTermination p 1 (β θ) x f) f (fun x => hS0 x f)
        (by rw [← hn]; exact hf)
      filter_upwards [hkeep f fun x hx => (hSzero x f (h0 x hx)).2, hnear] with t ht ht'
      rw [hn]
      refine sum_eq_zero fun x _ => ?_
      by_cases hx : d x = 0
      · simp [hx]
      · rw [hrel (β t) (hdet (β t) (fun y => (ht' y).1) fun y => (ht' y).2.le), ht x hx]
        simp [(hSzero x f (h0 x hx)).1])
  -- Weights of the visits.
  have hVm : ∀ y, ∑ x, d x * arrivalVisits p 1 (β θ) x y = m θ y / β θ y := by
    intro y
    rw [hm, eq_div_iff (hβ0 y).ne', sum_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [arrivalTermination, Matrix.mul_diagonal]
    ring
  have hUn : ∀ y, ∑ x, d x * startVisits p 1 (β θ) x y = n θ y / β θ y := by
    intro y
    rw [hn, eq_div_iff (hβ0 y).ne', sum_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [startTermination, Matrix.mul_diagonal]
    ring
  -- Reachability: if `x` gives `f` mass `0` on arrival and `y` does not, `x` gives `y` mass `0`.
  have hreach : ∀ x y f, arrivalTermination p 1 (β θ) x f = 0 →
      arrivalTermination p 1 (β θ) y f ≠ 0 → arrivalTermination p 1 (β θ) x y = 0 := by
    intro x y f hxf hyf
    let Z := univ.filter fun x => arrivalTermination p 1 (β θ) x f = 0
    have hcl : ∀ x ∈ Z, ∀ z, p x z ≠ 0 → z ∈ Z := fun x hx z hz =>
      mem_filter.2 ⟨mem_univ z,
        (arrivalTermination_closed p hp0 hp1 (β θ) hβ0 hβ1 x f (mem_filter.1 hx).2).2 z hz⟩
    have hyZ : y ∉ Z := fun h => hyf (mem_filter.1 h).2
    exact arrivalTermination_vanish p hp0 hp1 (β θ) hβ0 (fun y => (hβ1 y).le) Z y hcl
      (fun x' hx' => by
        by_contra h
        exact hyZ (hcl x' hx' y h)) x (mem_filter.2 ⟨mem_univ x, hxf⟩)
  -- A final state of positive mass is reached from a start state of positive weight.
  have hpos : ∀ (Q : S → S → ℝ) (μ : S → ℝ) (y : S), (∀ f, μ f = ∑ x, d x * Q x f) →
      μ y ≠ 0 → ∃ x, d x ≠ 0 ∧ Q x y ≠ 0 := by
    intro Q μ y hμ hy
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact hy (by
      rw [hμ]
      exact sum_eq_zero fun x _ => by
        by_cases hx : d x = 0
        · simp [hx]
        · simp [hall x hx])
  refine ⟨hA.congr_deriv ?_, hB.congr_deriv ?_, fun y => ?_, fun y => ?_⟩
  · rw [sum_deriv_mul]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [hVm y]
    ring
  · rw [sum_deriv_mul]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    have hlog : Real.log (n θ y) - ∑ f, startTermination p 1 (β θ) y f * Real.log (n θ f) =
        (1 - β θ y) * (Real.log (n θ y) -
          ∑ f, arrivalTermination p 1 (β θ) y f * Real.log (n θ f)) := by
      simp only [hrel (β θ) hdetθ, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq,
        mem_univ, ↓reduceIte, mul_assoc, ← mul_sum]
      ring
    have h1 : (1 : ℝ) - β θ y ≠ 0 := sub_ne_zero.2 (hβ1 y).ne'
    rw [hUn y, hlog]
    field_simp
  · -- The start model.
    have hrowsS : ∀ y, ∑ f, startTermination p 1 (β θ) y f = 1 := by
      intro y
      simp only [hrel (β θ) hdetθ, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum,
        hrows y]
      ring
    refine sum_second_term d _ (n θ) (hn θ) hrowsS y fun f hy hf => ?_
    by_contra hyf
    have h0 := hsupp (fun x f => startTermination p 1 (β θ) x f) f (fun x => hS0 x f)
      (by rw [← hn]; exact hf)
    have hyf' : y ≠ f := by
      rintro rfl
      exact hy hf
    have hPyf : arrivalTermination p 1 (β θ) y f ≠ 0 := by
      intro h
      apply hyf
      rw [hrel (β θ) hdetθ, h]
      simp [hyf']
    obtain ⟨x, hdx, hSxy⟩ := hpos (fun x y => startTermination p 1 (β θ) x y) (n θ) y (hn θ) hy
    obtain ⟨-, hxf⟩ := hSzero x f (h0 x hdx)
    have hxy : arrivalTermination p 1 (β θ) x y = 0 := hreach x y f hxf hPyf
    have hxy' : x ≠ y := by
      rintro rfl
      exact hPyf hxf
    apply hSxy
    rw [hrel (β θ) hdetθ, hxy]
    simp [hxy']
  · -- The arrival model.
    refine sum_second_term d _ (m θ) (hm θ) hrows y fun f hy hf => ?_
    by_contra hyf
    have h0 := hsupp (fun x f => arrivalTermination p 1 (β θ) x f) f (fun x => hP0 x f)
      (by rw [← hm]; exact hf)
    obtain ⟨x, hdx, hPxy⟩ :=
      hpos (fun x y => arrivalTermination p 1 (β θ) x y) (m θ) y (hm θ) hy
    exact hPxy (hreach x y f (h0 x hdx) hyf)

end Cslib.Algorithms.Lean.MarkovDecision.OptionTermination
