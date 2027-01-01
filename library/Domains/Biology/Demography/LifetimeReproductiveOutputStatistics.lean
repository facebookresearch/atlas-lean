/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Demography.LifetimeReproductiveOutput
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Variance, coefficient of variation, Crow's index and skewness of lifetime reproductive output

For the Markov chain with rewards of `Domains.Biology.Demography.LifetimeReproductiveOutput`, with
at least one living and at least one dead state, a substochastic block $U$ of spectral radius
$\rho(U) < 1$, and reward laws out of the living states with finite moments of every positive
order, the lifetime reproductive output $L$ from a living state $j$ has raw moments
$\rho_k(j) = \mathbb E_j(L^k)$. The theorem `lifetime_reproductive_output_statistics` computes
from them the variance $V = \rho_2 - \rho_1^2$; the coefficient of variation
$\mathrm{CV} = \mathrm{diag}(\rho_1)^{-1}\sqrt V$ when every mean is nonzero; Crow's
opportunity for selection $I = \mathrm{CV}^2$ at a state with nonzero mean; and the skewness
$(\rho_3 - 3\rho_2\rho_1 + 2\rho_1^3)V^{-3/2}$ at a state with positive variance.

## Implementation notes

The theorem keeps the full name, statement and docstring it had as a wanted statement in
`WantedExt.Biology.LifetimeReproductiveOutputWanted` (`WantedExt/README.md`), so it is declared in
that namespace, as is the statement on $R_0$ in
`Domains.Biology.Demography.LifetimeReproductiveOutputR0`. The theorem
`lifetime_reproductive_output_moments` makes $L$, $L^2$ and $L^3$ integrable. The variance is then
Mathlib's `variance_eq_sub`, the third central moment expands by linearity of the integral, and
$V^{-3/2} = (V^{3/2})^{-1}$ for $V > 0$. The proofs are derived here.

## References

* H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive output",
  PLoS ONE 6(6) (2011), e20809: Proposition 1, Eqs. (10)–(13) (the moments), and Eqs. (24)–(27)
  (the variance, standard deviation, coefficient of variation and skewness, with the coefficient of
  variation as the square root of Crow's index).
* S. F. van Daalen and H. Caswell, "Lifetime reproductive output: individual stochasticity,
  variance, and sensitivity analysis", Theoretical Ecology 10 (2017), 355–374: Theorem 1 (the
  moments) and Eqs. (20)–(24) (the mean, variance, standard deviation, coefficient of variation and
  Crow's index).
-/

@[expose] public section

namespace WantedExt.Biology.LifetimeReproductiveOutputWanted

open MeasureTheory ProbabilityTheory Domains.Biology.Demography.LifetimeReproductiveOutput
open scoped BigOperators ENNReal Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **Variance, coefficient of variation, Crow's index and skewness of lifetime reproductive
output.** For the same process, the variance of lifetime output from state `j` is
`V = ρ₂ − ρ₁²`; when every mean `ρ₁ j` is nonzero, the coefficient of variation is
`CV = diag(ρ₁)⁻¹ √V`; at a state with nonzero mean, Crow's opportunity for selection is
`I = CV²`; and at a state with positive variance, the skewness is
`(ρ₃ − 3 ρ₂ ρ₁ + 2 ρ₁³) V^(−3/2)`. All are computed from the actual lifetime output.
Here `τ` and `α` are arbitrary natural numbers (Caswell and van Daalen–Caswell assume `τ, α ≥ 1`;
the degenerate cases `τ = 0` or `α = 0` are derived here), the column-stochastic transition matrix
`P = [U 0; M 1]` has `ρ(U) < 1`, and every reward law out of a living state has finite moments of
every positive order.

Sources: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, Analysis and Proposition 1, Eqs. (10)–(13),
https://doi.org/10.1371/journal.pone.0020809; S. F. van Daalen and H. Caswell,
"Lifetime reproductive output: individual stochasticity, variance, and sensitivity analysis",
Theoretical Ecology 10 (2017), 355–374, Theorem 1, Eqs. (2)–(4), (10)–(24),
https://doi.org/10.1007/s12080-017-0335-2. -/
theorem lifetime_reproductive_output_statistics
    (τ α : ℕ)
    (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α))
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    let ρ := lifetimeMoments μ
    let V := fun j => variance lifetimeOutput (μ j)
    let CV := fun j => Real.sqrt (V j) / ρ 1 j
    let I := fun j => V j / (ρ 1 j) ^ 2
    let Sk := fun j => (∫ ω, (lifetimeOutput ω - ρ 1 j) ^ 3 ∂μ j) /
      Real.rpow (V j) (3 / 2 : ℝ)
    (V = ρ 2 - ρ 1 * ρ 1) ∧
    ((∀ j, ρ 1 j ≠ 0) →
      CV = (Matrix.diagonal (ρ 1))⁻¹.mulVec (fun j => Real.sqrt (V j))) ∧
    (∀ j, ρ 1 j ≠ 0 → I j = CV j * CV j) ∧
    (∀ j, 0 < V j →
      Sk j = (ρ 3 j - 3 * ρ 2 j * ρ 1 j + 2 * (ρ 1 j) ^ 3) *
        Real.rpow (V j) (-3 / 2 : ℝ)) := by
  intro ρ V CV I Sk
  have hμ := hprocess.2.1
  have hmom := lifetime_reproductive_output_moments τ α U M hP hU q μ hprocess
  dsimp only at hmom
  obtain ⟨-, hL, -⟩ := hmom
  have hL1 : ∀ j, Integrable lifetimeOutput (μ j) := fun j => by simpa using hL 1 le_rfl j
  have hL2 : ∀ j, Integrable (fun ω => lifetimeOutput ω ^ 2) (μ j) := fun j => hL 2 (by norm_num) j
  have hL3 : ∀ j, Integrable (fun ω => lifetimeOutput ω ^ 3) (μ j) := fun j => hL 3 (by norm_num) j
  have hρ : ∀ k j, ρ k j = ∫ ω, lifetimeOutput ω ^ k ∂μ j := fun k j => rfl
  have hV : ∀ j, V j = ρ 2 j - ρ 1 j * ρ 1 j := by
    intro j
    change variance lifetimeOutput (μ j) = _
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq (hL1 j).aestronglyMeasurable).2 (hL2 j)),
      hρ, hρ]
    simp [sq]
  have hV0 : ∀ j, 0 ≤ V j := fun j => variance_nonneg _ _
  refine ⟨funext hV, fun h0 => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hinv : (Matrix.diagonal (ρ 1))⁻¹ = Matrix.diagonal fun j => (ρ 1 j)⁻¹ :=
      Matrix.inv_eq_left_inv (by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal (funext fun j => inv_mul_cancel₀ (h0 j)))
    funext j
    rw [hinv, Matrix.mulVec_diagonal]
    exact div_eq_inv_mul _ _
  · change V j / ρ 1 j ^ 2 = Real.sqrt (V j) / ρ 1 j * (Real.sqrt (V j) / ρ 1 j)
    rw [div_mul_div_comm, Real.mul_self_sqrt (hV0 j), sq]
  · have hm : ∫ ω, (lifetimeOutput ω - ρ 1 j) ^ 3 ∂μ j =
        ρ 3 j - 3 * ρ 2 j * ρ 1 j + 2 * ρ 1 j ^ 3 := by
      have hexp : (fun ω : RewardPath τ α => (lifetimeOutput ω - ρ 1 j) ^ 3) = fun ω =>
          lifetimeOutput ω ^ 3 - 3 * ρ 1 j * lifetimeOutput ω ^ 2 +
            3 * ρ 1 j ^ 2 * lifetimeOutput ω - ρ 1 j ^ 3 := by
        funext ω
        ring
      have i2 : Integrable (fun ω => 3 * ρ 1 j * lifetimeOutput ω ^ 2) (μ j) :=
        (hL2 j).const_mul _
      have i1 : Integrable (fun ω => 3 * ρ 1 j ^ 2 * lifetimeOutput ω) (μ j) :=
        (hL1 j).const_mul _
      have i32 : Integrable (fun ω => lifetimeOutput ω ^ 3 - 3 * ρ 1 j * lifetimeOutput ω ^ 2)
          (μ j) := (hL3 j).sub i2
      have i321 : Integrable (fun ω => lifetimeOutput ω ^ 3 - 3 * ρ 1 j * lifetimeOutput ω ^ 2 +
          3 * ρ 1 j ^ 2 * lifetimeOutput ω) (μ j) := i32.add i1
      rw [hexp, integral_sub i321 (integrable_const _), integral_add i32 i1,
        integral_sub (hL3 j) i2, integral_const_mul, integral_const_mul, hρ 3, hρ 2, hρ 1]
      simp only [pow_one, integral_const, probReal_univ, smul_eq_mul]
      ring
    change (∫ ω, (lifetimeOutput ω - ρ 1 j) ^ 3 ∂μ j) / Real.rpow (V j) (3 / 2 : ℝ) =
      (ρ 3 j - 3 * ρ 2 j * ρ 1 j + 2 * ρ 1 j ^ 3) * Real.rpow (V j) (-3 / 2 : ℝ)
    rw [hm, Real.rpow_eq_pow, Real.rpow_eq_pow, show (-3 / 2 : ℝ) = -(3 / 2) by ring,
      Real.rpow_neg (hV0 j), div_eq_mul_inv]

end WantedExt.Biology.LifetimeReproductiveOutputWanted
