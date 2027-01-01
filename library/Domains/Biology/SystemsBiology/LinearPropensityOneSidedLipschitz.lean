/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IsLUB

/-!
# The one-sided Lipschitz constant of a reaction network with linear propensities

A reaction network on `D` species with `R` reactions has an integer `D × R` stoichiometric
matrix `N`, whose column `r` is minus the state change of reaction `r`, and propensities `w_r`.
The drift of its reaction-rate equation `ẋ = F(x)` is `F(x) = -N w(x)` (`drift`). A map `F` on
`ℝ^D` satisfies the one-sided Lipschitz condition with constants `M` and `μ`
(`OneSidedLipschitz`) when `(x - y) · (F(x) - F(y)) ≤ (M + μ ‖x + y‖₁) ‖x - y‖²` for all `x`
and `y`, with the Euclidean inner product and norm and `‖v‖₁ = ∑ᵢ |vᵢ|`. The Euclidean
logarithmic norm of a real square matrix `G` (`logNorm`) is the smallest `m` with
`v · (G v) ≤ m ‖v‖²` for every vector `v`.

For linear propensities `w_r(x) = q_rᵀ x`, where `q_r` is column `r` of a real `D × R` matrix `Q`
(`linearPropensity`), the drift is `F(x) = -N Qᵀ x`. It satisfies the one-sided Lipschitz
condition with `M` the Euclidean logarithmic norm of `-N Qᵀ` and `μ = 0`, for all real vectors
`x` and `y` (`oneSidedLipschitz_drift_linearPropensity`). No sign condition on `Q` is used.

## Main definitions

* `drift`: the drift `F(x) = -N w(x)` of the reaction-rate equation.
* `linearPropensity`: the linear propensities `w(x) = Qᵀ x`.
* `OneSidedLipschitz`: the one-sided Lipschitz condition with constants `M` and `μ`.
* `logNorm`: the Euclidean logarithmic norm of a real square matrix.

## Main results

* `oneSidedLipschitz_drift_linearPropensity`: for linear propensities the drift satisfies the
  one-sided Lipschitz condition with `M` the logarithmic norm of `-N Qᵀ` and `μ = 0`.

## Proof

The admissible constants `m` form a closed set: an intersection of closed half-lines, one for
each vector `v`. The set contains `∑ᵢ ∑ⱼ |Gᵢⱼ|`, since `|vᵢ vⱼ| ≤ ‖v‖²` for all `i` and `j`. For
`D ≥ 1` it is bounded below by `G₀₀`, the value at the first unit vector, so it contains its
infimum. For `D = 0` both sides of the inequality are `0`. The drift is linear,
`F(x) - F(y) = -N Qᵀ (x - y)`, so the condition with `μ = 0` is the defining inequality at
`v = x - y`.

## References

* S. Engblom, *On the Stability of Stochastic Jump Kinetics*, Applied Mathematics 5 (2014),
  3217–3239, Proposition 3.5 in the numbering of arXiv:1202.3892 (not read; unverified).
-/

namespace Domains.Biology.SystemsBiology.JumpKinetics

open Matrix

variable {D R : ℕ}

@[expose] public section

/-- **Drift of the reaction-rate equation.** For a reaction network on `D` species with `R`
reactions, integer stoichiometric matrix `N` (column `r` is minus the state change of reaction
`r`) and propensity vector `w`, the drift of the reaction-rate equation `ẋ = F(x)` is
`F(x) = -N w(x)`.

Source: S. Engblom, *On the Stability of Stochastic Jump Kinetics*, Applied Mathematics 5
(2014), 3217–3239 (setting of Proposition 3.5, in the numbering of arXiv:1202.3892)
(not read; unverified). -/
def drift (N : Matrix (Fin D) (Fin R) ℤ) (w : (Fin D → ℝ) → Fin R → ℝ) (x : Fin D → ℝ) :
    Fin D → ℝ :=
  -(N.map (Int.cast : ℤ → ℝ) *ᵥ w x)

/-- **Linear propensities.** The propensities `w_r(x) = q_rᵀ x`, where `q_r` is column `r` of a
real `D × R` matrix `Q`, that is, `w(x) = Qᵀ x`.

Source: S. Engblom, *On the Stability of Stochastic Jump Kinetics*, Applied Mathematics 5
(2014), 3217–3239 (Proposition 3.5, in the numbering of arXiv:1202.3892)
(not read; unverified). -/
def linearPropensity (Q : Matrix (Fin D) (Fin R) ℝ) (x : Fin D → ℝ) : Fin R → ℝ :=
  Qᵀ *ᵥ x

/-- **One-sided Lipschitz condition.** A map `F` on `ℝ^D` satisfies the one-sided Lipschitz
condition with constants `M` and `μ` when
`(x - y) · (F(x) - F(y)) ≤ (M + μ ‖x + y‖₁) ‖x - y‖²` for all `x, y ∈ ℝ^D`. Here `·` is the
Euclidean inner product, `‖v‖² = v · v` is the squared Euclidean norm and `‖v‖₁ = ∑ᵢ |vᵢ|`.
The bound depends on the states through `‖x + y‖₁`. For a time-dependent field with a bound
`ν(t) ‖u - v‖²` that depends only on the time `t`, see
`MathlibExt.Analysis.Numerical.OneSidedLipschitzWith`.

Source: S. Engblom, *On the Stability of Stochastic Jump Kinetics*, Applied Mathematics 5
(2014), 3217–3239 (setting of Proposition 3.5, in the numbering of arXiv:1202.3892)
(not read; unverified). -/
def OneSidedLipschitz (F : (Fin D → ℝ) → Fin D → ℝ) (M μ : ℝ) : Prop :=
  ∀ x y : Fin D → ℝ,
    (x - y) ⬝ᵥ (F x - F y) ≤ (M + μ * ∑ i, |x i + y i|) * ((x - y) ⬝ᵥ (x - y))

/-- **Euclidean logarithmic norm.** The Euclidean logarithmic norm of a real square matrix `G` is
the smallest `m` with `v · (G v) ≤ m ‖v‖²` for every vector `v`, where `·` is the Euclidean inner
product and `‖v‖² = v · v`. For `D = 0` every `m` qualifies and the infimum is read as `0`. For
the matrix measure of a continuous linear operator for the operator norm of a real normed space,
defined through `(‖1 + h A‖ - 1) / h`, see `MathlibExt.Analysis.ODE.Contraction.matrixMeasure`.

Source: S. Engblom, *On the Stability of Stochastic Jump Kinetics*, Applied Mathematics 5
(2014), 3217–3239 (Proposition 3.5, in the numbering of arXiv:1202.3892)
(not read; unverified). -/
noncomputable def logNorm (G : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  sInf {m : ℝ | ∀ v : Fin D → ℝ, v ⬝ᵥ (G *ᵥ v) ≤ m * (v ⬝ᵥ v)}

end

/-- The quadratic form of `G` is at most `∑ᵢ ∑ⱼ |Gᵢⱼ|` times the squared Euclidean norm. -/
private theorem dotProduct_mulVec_le_sum_abs (G : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ) :
    v ⬝ᵥ (G *ᵥ v) ≤ (∑ i, ∑ j, |G i j|) * (v ⬝ᵥ v) := by
  have hsq (i : Fin D) : v i * v i ≤ v ⬝ᵥ v := by
    unfold dotProduct
    exact Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg (v k))
      (Finset.mem_univ i)
  have hterm (i j : Fin D) : v i * (G i j * v j) ≤ |G i j| * (v ⬝ᵥ v) := by
    have h₁ : v i * (G i j * v j) ≤ |G i j| * (|v i| * |v j|) :=
      calc v i * (G i j * v j) ≤ |v i * (G i j * v j)| := le_abs_self _
        _ = |G i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
    have h₂ : |v i| * |v j| ≤ v ⬝ᵥ v := by
      nlinarith [hsq i, hsq j, abs_mul_abs_self (v i), abs_mul_abs_self (v j),
        sq_nonneg (|v i| - |v j|)]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
  calc v ⬝ᵥ (G *ᵥ v) = ∑ i, ∑ j, v i * (G i j * v j) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |G i j| * (v ⬝ᵥ v) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (∑ i, ∑ j, |G i j|) * (v ⬝ᵥ v) := by simp only [Finset.sum_mul]

/-- The logarithmic norm satisfies its defining inequality. -/
private theorem dotProduct_mulVec_le_logNorm (G : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ) :
    v ⬝ᵥ (G *ᵥ v) ≤ logNorm G * (v ⬝ᵥ v) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp [dotProduct]
  · set S : Set ℝ := {m : ℝ | ∀ v : Fin D → ℝ, v ⬝ᵥ (G *ᵥ v) ≤ m * (v ⬝ᵥ v)} with hS
    have hclosed : IsClosed S := by
      have h : S = ⋂ v : Fin D → ℝ, {m : ℝ | v ⬝ᵥ (G *ᵥ v) ≤ m * (v ⬝ᵥ v)} := by
        ext m
        simp [hS]
      rw [h]
      exact isClosed_iInter fun v =>
        isClosed_le continuous_const (continuous_id.mul continuous_const)
    have hne : S.Nonempty := ⟨∑ i, ∑ j, |G i j|, dotProduct_mulVec_le_sum_abs G⟩
    have hbdd : BddBelow S := by
      refine ⟨G ⟨0, hD⟩ ⟨0, hD⟩, fun m hm => ?_⟩
      simpa using hm (Pi.single ⟨0, hD⟩ 1)
    exact hclosed.csInf_mem hne hbdd v

/-- **The one-sided Lipschitz constant `M` for linear propensities.** Let `N` be the integer
stoichiometric matrix of a reaction network on `D` species with `R` reactions, and let the
propensities be linear, `w_r(x) = q_rᵀ x`, where `q_r` is column `r` of a real `D × R` matrix `Q`.
Then the drift `F(x) = -N Qᵀ x` of the reaction-rate equation satisfies the one-sided Lipschitz
condition `(x - y) · (F(x) - F(y)) ≤ (M + μ ‖x + y‖₁) ‖x - y‖²` for all `x, y ∈ ℝ^D`, with `M`
the Euclidean logarithmic norm of `-N Qᵀ` and `μ = 0`.

Source: S. Engblom, *On the Stability of Stochastic Jump Kinetics*, Applied Mathematics 5
(2014), 3217–3239 (Proposition 3.5, in the numbering of arXiv:1202.3892)
(not read; unverified). -/
public theorem oneSidedLipschitz_drift_linearPropensity (N : Matrix (Fin D) (Fin R) ℤ)
    (Q : Matrix (Fin D) (Fin R) ℝ) :
    OneSidedLipschitz (drift N (linearPropensity Q))
      (logNorm (-(N.map (Int.cast : ℤ → ℝ) * Qᵀ))) 0 := by
  set G : Matrix (Fin D) (Fin D) ℝ := -(N.map (Int.cast : ℤ → ℝ) * Qᵀ) with hG
  have hF (x y : Fin D → ℝ) :
      drift N (linearPropensity Q) x - drift N (linearPropensity Q) y = G *ᵥ (x - y) := by
    simp only [drift, linearPropensity, hG, neg_mulVec, mulVec_mulVec, mulVec_sub]
  intro x y
  rw [hF, zero_mul, add_zero]
  exact dotProduct_mulVec_le_logNorm G (x - y)

end Domains.Biology.SystemsBiology.JumpKinetics
