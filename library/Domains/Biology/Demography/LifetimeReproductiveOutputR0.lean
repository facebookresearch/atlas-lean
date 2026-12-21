/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Demography.LifetimeReproductiveOutput
public import Domains.Biology.Epidemiology.NextGenerationMatrix

import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec

/-!
# Mean lifetime reproductive output of a newborn and $R_0$

For the Markov chain with rewards of `Domains.Biology.Demography.LifetimeReproductiveOutput`, with
at least one living and at least one dead state, a block $U$ among the living states of spectral
radius $\rho(U) < 1$, and reward laws out of the living states with finite moments of every
positive order, suppose that every offspring is born in the stage `newborn` and that a transition
out of a living state $j$ pays $f_j \ge 0$ on average. The theorem
`lifetime_reproductive_output_R0` shows that the mean lifetime output is $\rho_1 = N^{\mathsf T} f$,
with $N = (I - U)^{-1}$, and that the mean lifetime output of a newborn is
$f \cdot N e_{\mathrm{newborn}}$, the basic reproduction number $R_0 = \rho(F N)$ of the
next-generation matrix with fertility $F = e_{\mathrm{newborn}} f^{\mathsf T}$.

## Implementation notes

The theorem keeps the full name, statement and docstring it had as a wanted statement in
`WantedExt.Biology.LifetimeReproductiveOutputWanted` (`WantedExt/README.md`), so it is declared in
that namespace, as is `lifetime_reproductive_output_statistics` in
`Domains.Biology.Demography.LifetimeReproductiveOutputStatistics`; the wanted module held nothing
else and is removed. $\rho_1 = N^{\mathsf T} f$ is the first moment of
`lifetime_reproductive_output_moments`, since the columns of $P$ sum to $1$. The matrix
$F N = e_{\mathrm{newborn}} (N^{\mathsf T} f)^{\mathsf T}$ has rank one, so its spectral radius is
$(N^{\mathsf T} f)_{\mathrm{newborn}}$ (`Matrix.spectralRadius_vecMulVec`), which is nonnegative
because $f \ge 0$ and $N \ge 0$. The proofs are derived here.

## References

* H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive output",
  PLoS ONE 6(6) (2011), e20809: Proposition 1, Eqs. (10)–(13) (the moments).
* S. F. van Daalen and H. Caswell, "Lifetime reproductive output: individual stochasticity,
  variance, and sensitivity analysis", Theoretical Ecology 10 (2017), 355–374: Theorem 1 (the
  moments).
-/

@[expose] public section

namespace WantedExt.Biology.LifetimeReproductiveOutputWanted

open MeasureTheory ProbabilityTheory Domains.Biology.Demography.LifetimeReproductiveOutput
open scoped BigOperators ENNReal Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **Mean lifetime reproductive output of a newborn and `R₀`.** For the same process, suppose
all offspring are born in the single stage `newborn`, with nonnegative fecundities `f`, so that
`F = e_newborn fᵀ`, and the mean reward of a transition out of living state `j` is `f j`. Then
`ρ₁ = Nᵀ f`, `ρ₁(newborn) = f · N e_newborn`, and `ρ₁(newborn) = R₀ = ρ(F N)` with
`N = (1 − U)⁻¹`, the basic reproduction number `R0 F (1 − U)` of the next-generation matrix.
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
theorem lifetime_reproductive_output_R0
    (τ α : ℕ)
    (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α))
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    let R := rewardMoments q
    let N := (1 - U)⁻¹
    let ρ := lifetimeMoments μ
    ∀ (newborn : Fin τ) (f : Fin τ → ℝ) (F : Matrix (Fin τ) (Fin τ) ℝ),
      (∀ j, 0 ≤ f j) → F = Matrix.vecMulVec (Pi.single newborn 1) f →
      R 1 = (fun _ s => Sum.elim f (fun _ => 0) s) →
      ρ 1 = N.transpose.mulVec f ∧
      ρ 1 newborn = dotProduct f (N.mulVec (Pi.single newborn 1)) ∧
      ρ 1 newborn = MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 F (1 - U) := by
  intro R N ρ newborn f F hf hF hR1
  have hU' : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1 := by
    simpa only [Complex.coe_algebraMap] using hU
  have hU0 : ∀ i j, 0 ≤ U i j := fun i j => by simpa using hP.1 (Sum.inl i) (Sum.inl j)
  have hN0 : ∀ i j, 0 ≤ N i j := Matrix.inv_one_sub_nonneg hU0 hU'
  have hcol : ∀ j, ∑ i, U i j + ∑ a, M a j = 1 := fun j => by
    simpa [Fintype.sum_sum_type] using (Matrix.mem_colStochastic_iff_sum.1 hP).2 (Sum.inl j)
  have hR1' : ∀ s j, rewardMoments q 1 s (Sum.inl j) = f j := fun s j => by
    simpa using congrFun (congrFun hR1 s) (Sum.inl j)
  have hmom := lifetime_reproductive_output_moments τ α U M hP hU q μ hprocess
  dsimp only at hmom
  obtain ⟨-, -, -, hρ1, -⟩ := hmom
  -- the mean output is `Nᵀ f`: each transition out of `j` pays `f j` on average
  have h1 : ρ 1 = N.transpose.mulVec f := by
    refine hρ1.trans (congrArg (fun v => ((1 - U)⁻¹).transpose.mulVec v) (funext fun j => ?_))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [Matrix.hadamard_apply, hR1', ← Finset.sum_mul]
    linear_combination f j * hcol j
  -- the mean output from the newborn stage
  have h2 : ρ 1 newborn = ∑ i, f i * N i newborn := by
    rw [h1]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  · -- `F N = e_newborn (Nᵀ f)ᵀ` has rank one, so its spectral radius is `(Nᵀ f) newborn`
    have hFN : (F * (1 - U)⁻¹).map (algebraMap ℝ ℂ) = Matrix.vecMulVec
        (fun i => ((Pi.single newborn (1 : ℝ) : Fin τ → ℝ) i : ℂ))
        (fun k => ((∑ i, f i * N i k : ℝ) : ℂ)) := by
      ext i k
      simp [hF, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc, N]
    have hnn : 0 ≤ ∑ i, f i * N i newborn :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hN0 i newborn)
    have hdot : (fun k => ((∑ i, f i * N i k : ℝ) : ℂ)) ⬝ᵥ
        (fun i => ((Pi.single newborn (1 : ℝ) : Fin τ → ℝ) i : ℂ)) =
        ((∑ i, f i * N i newborn : ℝ) : ℂ) := by
      rw [dotProduct, Finset.sum_eq_single newborn]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    rw [h2, MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0, hFN,
      Matrix.spectralRadius_vecMulVec, hdot, ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real,
      Real.norm_of_nonneg hnn]


end WantedExt.Biology.LifetimeReproductiveOutputWanted
