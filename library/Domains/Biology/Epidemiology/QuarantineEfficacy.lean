/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Quarantine efficacy as a phase-type escape probability

An infected traveller passes through the stages `(L₁, L₂, D₁, D₂, U₁, U₂, Rᴰ, Rᵁ, M)` of the
variant-importation model of Arino et al. (2021). The efficacy of a quarantine of length `t` is
the probability that, at release, the traveller is no longer in an unobserved infected state.

## Main definitions

* `WantedExt.Biology.QuarantineEfficacyWanted.stageGenerator`: the column generator `T`.
* `WantedExt.Biology.QuarantineEfficacyWanted.stateDistribution`: the distribution
  `exp(t T) C₀` of one traveller at time `t`.
* `WantedExt.Biology.QuarantineEfficacyWanted.quarantineEfficacy`: the efficacy
  `1 - u exp(t T) C₀`.

## Main results

* `WantedExt.Biology.QuarantineEfficacyWanted.quarantine_efficacy_poisson_releases`: the
  reproduction number is `β (η/ε₂ + 2pξ/γ + 2(1-p)/γ) S₀`; the efficacy lies in `[0, 1]`, is
  nondecreasing, starts at `0` and tends to `1`; and the releases that still carry an
  unobserved infection form a Poisson process of rate `(1 - c(tq)) λ`.

## Implementation notes

No transition enters an unobserved state from outside, so the unobserved mass of
`x = exp(t T) C₀` has derivative `-p ε₂ x_{L₂} - γ x_{U₂} ≤ 0`, and the efficacy is
nondecreasing. The weighted mass `4 x_{L₁} + 3 x_{L₂} + 2 x_{U₁} + x_{U₂}` decays at least at
the rate `min (min ε₁ ε₂) γ / 4`, so the efficacy tends to `1`. The release process is
`ProbabilityTheory.IsPoissonProcess.thinning` applied to the marks `Z i ∈ unobserved`.

## References

* J. Arino, P.-Y. Boëlle, E. Milliken and S. Portet, *Risk of COVID-19 variant importation –
  How useful are travel control measures?*, Infectious Disease Modelling 6 (2021), 875,
  https://doi.org/10.1016/j.idm.2021.06.006.
-/

@[expose] public section

namespace WantedExt.Biology.QuarantineEfficacyWanted

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

/-- The column generator on the ordered states
`(L₁, L₂, D₁, D₂, U₁, U₂, Rᴰ, Rᵁ, M)`, indexed from zero.
Entry `T i j` is the rate from `j` to `i`. The transitions are `L₁ → L₂` at rate `ε₁`,
`L₂ → D₁` at `p ε₂` and `L₂ → U₁` at `(1 - p) ε₂`, `D₁ → D₂` and `U₁ → U₂` at `γ`, `D₂ → Rᴰ` at
`(1 - δ) γ` and `D₂ → M` at `δ γ`, and `U₂ → Rᵁ` at `γ`. Each diagonal entry of a transient
state is minus its total outflow, and the columns of the absorbing states `Rᴰ, Rᵁ, M` are zero.
Arino et al. (2021) use this matrix for `ε₁, ε₂, γ > 0` and `p, δ ∈ [0, 1]`.
Source: Arino et al. (2021), Appendix A.1 and Appendix B.2. -/
def stageGenerator (ε₁ ε₂ γ p δ : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j => match i.val, j.val with
    | 0, 0 => -ε₁
    | 1, 0 => ε₁
    | 1, 1 => -ε₂
    | 2, 1 => p * ε₂
    | 4, 1 => (1 - p) * ε₂
    | 2, 2 => -γ
    | 3, 2 => γ
    | 3, 3 => -γ
    | 6, 3 => (1 - δ) * γ
    | 8, 3 => δ * γ
    | 4, 4 => -γ
    | 5, 4 => γ
    | 5, 5 => -γ
    | 7, 5 => γ
    | _, _ => 0

/-- The unobserved infected states `L₁, L₂, U₁, U₂`: the indices `0, 1, 4, 5` of the order
`(L₁, L₂, D₁, D₂, U₁, U₂, Rᴰ, Rᵁ, M)`. -/
def unobserved : Finset (Fin 9) := {0, 1, 4, 5}

/-- Evolution of an initial column distribution by `exp(t T)`.
The existing CTMC API uses row generators, so this is computed as
`C₀ ᵥ* ctmcTransition Tᵀ t`; `Matrix.exp_transpose` and `Matrix.vecMul_transpose`
identify it with `exp(t T) *ᵥ C₀`. -/
noncomputable def stateDistribution (T : Matrix (Fin 9) (Fin 9) ℝ)
    (C₀ : Fin 9 → ℝ) (t : ℝ) : Fin 9 → ℝ :=
  C₀ ᵥ* ctmcTransition Tᵀ t

/-- The efficacy `1 - u exp(t T) C₀`, with `u` indicating the unobserved infected states.
Its probability interpretation requires a normalized nonnegative initial distribution
and a valid column generator at nonnegative time. -/
noncomputable def quarantineEfficacy (T : Matrix (Fin 9) (Fin 9) ℝ)
    (C₀ : Fin 9 → ℝ) (t : ℝ) : ℝ :=
  1 - ∑ j ∈ unobserved, stateDistribution T C₀ t j

/-- The generator `stageGenerator` restricted to the six infected states
`(L₁, L₂, D₁, D₂, U₁, U₂)`, indexed from zero in the same order. Arino et al. (2021) use it for
`ε₁, ε₂, γ > 0` and `p, δ ∈ [0, 1]`.
Source: Arino et al. (2021), Appendix A.1 and Appendix B.2. -/
def infectedRestriction (ε₁ ε₂ γ p δ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => stageGenerator ε₁ ε₂ γ p δ (Fin.castLE (by decide) i) (Fin.castLE (by decide) j)

/-- `V`, the transition-rate matrix of the six infected states: the negation of
`infectedRestriction`. Arino et al. (2021) use it for `ε₁, ε₂, γ > 0` and `p ∈ [0, 1]`.
Source: Arino et al. (2021), Eq. (1) and Appendix B. -/
def nextGenV (ε₁ ε₂ γ p δ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  -infectedRestriction ε₁ ε₂ γ p δ

/-- The infectiousness weights `b = (0, η, ξ, ξ, 1, 1)` on the six infected states:
`L₁` is non-infectious, `L₂` has relative infectiousness `η`, detected cases have
relative infectiousness `ξ`, and undetected cases have relative infectiousness `1`.
Arino et al. (2021) take `η, ξ ∈ [0, 1]`.
Source: Arino et al. (2021), Eq. (1). -/
def infectionWeights (η ξ : ℝ) : Fin 6 → ℝ := ![0, η, ξ, ξ, 1, 1]

/-- The initial infected distribution `Π = e_{L₁}`: a new infection starts in `L₁`.
Source: Arino et al. (2021), Eq. (1). -/
def initialInfected : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

/-! ### The reproduction number -/

private lemma nextGenV_isLowerTriangular (ε₁ ε₂ γ p δ : ℝ) :
    (nextGenV ε₁ ε₂ γ p δ).IsLowerTriangular := by
  intro i j hij
  rw [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;>
    simp_all [nextGenV, infectedRestriction, stageGenerator, Fin.lt_def]

private lemma det_nextGenV (ε₁ ε₂ γ p δ : ℝ) :
    (nextGenV ε₁ ε₂ γ p δ).det = ε₁ * ε₂ * γ ^ 4 := by
  rw [Matrix.det_of_isLowerTriangular _ (nextGenV_isLowerTriangular ε₁ ε₂ γ p δ)]
  simp [Fin.prod_univ_succ, nextGenV, infectedRestriction, stageGenerator]
  ring

private lemma nextGenV_mulVec {ε₁ ε₂ γ : ℝ} (p δ : ℝ) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0)
    (hγ : γ ≠ 0) :
    nextGenV ε₁ ε₂ γ p δ *ᵥ ![1 / ε₁, 1 / ε₂, p / γ, p / γ, (1 - p) / γ, (1 - p) / γ] =
      initialInfected := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, nextGenV, infectedRestriction,
      stageGenerator, initialInfected] <;>
    field_simp <;> ring

private lemma reproductionNumber_eq {ε₁ ε₂ γ : ℝ} (p δ β η ξ S₀ : ℝ) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hγ : 0 < γ) :
    β * (((infectionWeights η ξ) ᵥ* (nextGenV ε₁ ε₂ γ p δ)⁻¹) ⬝ᵥ initialInfected) * S₀
      = β * (η / ε₂ + 2 * p * ξ / γ + 2 * (1 - p) / γ) * S₀ := by
  have hdet : IsUnit (nextGenV ε₁ ε₂ γ p δ).det := by
    rw [det_nextGenV]
    exact (by positivity : (0 : ℝ) < ε₁ * ε₂ * γ ^ 4).ne'.isUnit
  have hinv : (nextGenV ε₁ ε₂ γ p δ)⁻¹ *ᵥ initialInfected =
      ![1 / ε₁, 1 / ε₂, p / γ, p / γ, (1 - p) / γ, (1 - p) / γ] := by
    rw [← nextGenV_mulVec p δ hε₁.ne' hε₂.ne' hγ.ne', Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [← Matrix.dotProduct_mulVec, hinv]
  congr 2
  simp [dotProduct, Fin.sum_univ_succ, infectionWeights]
  field_simp
  ring

/-! ### The state distribution -/

private lemma isRateMatrix_transpose_stageGenerator {ε₁ ε₂ γ p δ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hγ : 0 < γ) (hp : p ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1) :
    IsRateMatrix (stageGenerator ε₁ ε₂ γ p δ)ᵀ := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hδ0, hδ1⟩ := hδ
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [stageGenerator] <;> nlinarith
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_succ, stageGenerator] <;> ring

private lemma hasDerivAt_stateDistribution (T : Matrix (Fin 9) (Fin 9) ℝ) (C₀ : Fin 9 → ℝ)
    (t : ℝ) (j : Fin 9) :
    HasDerivAt (fun s => stateDistribution T C₀ s j) ((T *ᵥ stateDistribution T C₀ t) j) t := by
  have hP := hasDerivAt_ctmcTransition_forward Tᵀ t
  have hentry (i : Fin 9) : HasDerivAt (fun s => ctmcTransition Tᵀ s i j)
      ((ctmcTransition Tᵀ t * Tᵀ) i j) t :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hP i) j
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hentry i).const_mul (C₀ i)
  have hval : (T *ᵥ stateDistribution T C₀ t) j =
      ∑ i, C₀ i * (ctmcTransition Tᵀ t * Tᵀ) i j := by
    simp only [stateDistribution, mulVec, vecMul, dotProduct, Matrix.mul_apply,
      transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hval]
  exact hsum

private lemma stateDistribution_nonneg {T : Matrix (Fin 9) (Fin 9) ℝ} {C₀ : Fin 9 → ℝ}
    (hT : IsRateMatrix Tᵀ) (hC₀ : ∀ j, 0 ≤ C₀ j) {t : ℝ} (ht : 0 ≤ t) (j : Fin 9) :
    0 ≤ stateDistribution T C₀ t j := by
  simp only [stateDistribution, vecMul, dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hC₀ i) (hT.ctmcTransition_nonneg ht i j)

private lemma sum_stateDistribution {T : Matrix (Fin 9) (Fin 9) ℝ} {C₀ : Fin 9 → ℝ}
    (hT : IsRateMatrix Tᵀ) (hC₀ : ∑ j, C₀ j = 1) (t : ℝ) :
    ∑ j, stateDistribution T C₀ t j = 1 := by
  simp only [stateDistribution, vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hT.sum_ctmcTransition, hC₀]

private lemma sum_unobserved (f : Fin 9 → ℝ) :
    ∑ j ∈ unobserved, f j = f 0 + f 1 + f 4 + f 5 := by
  simp [unobserved, Finset.sum_insert]
  ring

private lemma stageGenerator_mulVec (ε₁ ε₂ γ p δ : ℝ) (x : Fin 9 → ℝ) :
    (stageGenerator ε₁ ε₂ γ p δ *ᵥ x) 0 = -ε₁ * x 0 ∧
    (stageGenerator ε₁ ε₂ γ p δ *ᵥ x) 1 = ε₁ * x 0 - ε₂ * x 1 ∧
    (stageGenerator ε₁ ε₂ γ p δ *ᵥ x) 4 = (1 - p) * ε₂ * x 1 - γ * x 4 ∧
    (stageGenerator ε₁ ε₂ γ p δ *ᵥ x) 5 = γ * x 4 - γ * x 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, stageGenerator] <;> ring

/-! ### The efficacy -/

private lemma hasDerivAt_unobservedMass (ε₁ ε₂ γ p δ : ℝ) (C₀ : Fin 9 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ j ∈ unobserved, stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ s j)
      (-(p * ε₂) * stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ t 1 -
        γ * stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ t 5) t := by
  have h := HasDerivAt.fun_sum (u := unobserved) fun j _ =>
    hasDerivAt_stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ t j
  obtain ⟨h0, h1, h4, h5⟩ := stageGenerator_mulVec ε₁ ε₂ γ p δ
    (stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ t)
  refine h.congr_deriv ?_
  rw [sum_unobserved, h0, h1, h4, h5]
  ring

private lemma hasDerivAt_weightedMass (ε₁ ε₂ γ p δ : ℝ) (C₀ : Fin 9 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => 4 * stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ s 0 +
        3 * stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ s 1 +
        2 * stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ s 4 +
        stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ s 5)
      (-ε₁ * stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ t 0 -
        (1 + 2 * p) * ε₂ * stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ t 1 -
        γ * stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ t 4 -
        γ * stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ t 5) t := by
  have hd := hasDerivAt_stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ t
  obtain ⟨h0, h1, h4, h5⟩ := stageGenerator_mulVec ε₁ ε₂ γ p δ
    (stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ t)
  refine ((((hd 0).const_mul 4).add ((hd 1).const_mul 3)).add
    ((hd 4).const_mul 2)).add (hd 5) |>.congr_deriv ?_
  rw [h0, h1, h4, h5]
  ring

private lemma efficacy_properties {ε₁ ε₂ γ p δ : ℝ} {C₀ : Fin 9 → ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hγ : 0 < γ) (hp : p ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1)
    (hC₀_nonneg : ∀ j, 0 ≤ C₀ j) (hC₀_sum : ∑ j, C₀ j = 1)
    (hC₀_support : ∀ j, j ∉ unobserved → C₀ j = 0) :
    let c := quarantineEfficacy (stageGenerator ε₁ ε₂ γ p δ) C₀
    (∀ t : ℝ≥0, c t ∈ Set.Icc 0 1) ∧
    Monotone (fun t : ℝ≥0 => c t) ∧
    c 0 = 0 ∧
    Tendsto (fun t : ℝ≥0 => c t) atTop (𝓝 1) := by
  intro c
  have hT : IsRateMatrix (stageGenerator ε₁ ε₂ γ p δ)ᵀ :=
    isRateMatrix_transpose_stageGenerator hε₁ hε₂ hγ hp hδ
  set x := stateDistribution (stageGenerator ε₁ ε₂ γ p δ) C₀ with hx_def
  have hx0 : ∀ t : ℝ, 0 ≤ t → ∀ j, 0 ≤ x t j := fun t ht j =>
    stateDistribution_nonneg hT hC₀_nonneg ht j
  set m : ℝ → ℝ := fun t => ∑ j ∈ unobserved, x t j with hm_def
  have hc : ∀ t, c t = 1 - m t := fun t => rfl
  have hm_nonneg : ∀ t, 0 ≤ t → 0 ≤ m t := fun t ht =>
    Finset.sum_nonneg fun j _ => hx0 t ht j
  have hm_le : ∀ t, 0 ≤ t → m t ≤ 1 := fun t ht => by
    rw [← sum_stateDistribution hT hC₀_sum t]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hx0 t ht j
  have hm' : ∀ t, HasDerivAt m (-(p * ε₂) * x t 1 - γ * x t 5) t := fun t =>
    hasDerivAt_unobservedMass ε₁ ε₂ γ p δ C₀ t
  have hm_anti : AntitoneOn m (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hm' t).continuousAt.continuousWithinAt)
      (fun t _ => (hm' t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hm' t).deriv]
    have h1 := hx0 t ht.le 1
    have h5 := hx0 t ht.le 5
    have := mul_nonneg (mul_nonneg hp.1 hε₂.le) h1
    nlinarith
  have hm0 : m 0 = 1 := by
    have hx00 : x 0 = C₀ := by simp [hx_def, stateDistribution]
    simp only [hm_def, hx00]
    rw [← hC₀_sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hC₀_support j hj
  -- A weighted unobserved mass decays exponentially.
  set κ : ℝ := min (min ε₁ ε₂) γ / 4 with hκ_def
  have hκ : 0 < κ := by
    have : 0 < min (min ε₁ ε₂) γ := lt_min (lt_min hε₁ hε₂) hγ
    positivity
  have hκ₁ : 4 * κ ≤ ε₁ := by
    have := min_le_left (min ε₁ ε₂) γ
    have := min_le_left ε₁ ε₂
    linarith
  have hκ₂ : 4 * κ ≤ ε₂ := by
    have := min_le_left (min ε₁ ε₂) γ
    have := min_le_right ε₁ ε₂
    linarith
  have hκ₃ : 4 * κ ≤ γ := by
    have := min_le_right (min ε₁ ε₂) γ
    linarith
  set V : ℝ → ℝ := fun t => 4 * x t 0 + 3 * x t 1 + 2 * x t 4 + x t 5 with hV_def
  have hV' : ∀ t, HasDerivAt V
      (-ε₁ * x t 0 - (1 + 2 * p) * ε₂ * x t 1 - γ * x t 4 - γ * x t 5) t := fun t =>
    hasDerivAt_weightedMass ε₁ ε₂ γ p δ C₀ t
  set g : ℝ → ℝ := fun t => Real.exp (κ * t) * V t with hg_def
  have hg' : ∀ t, HasDerivAt g (Real.exp (κ * t) * (κ * V t +
      (-ε₁ * x t 0 - (1 + 2 * p) * ε₂ * x t 1 - γ * x t 4 - γ * x t 5))) t := by
    intro t
    have he : HasDerivAt (fun s => Real.exp (κ * s)) (Real.exp (κ * t) * κ) t := by
      simpa using ((hasDerivAt_id t).const_mul κ).exp
    refine (he.mul (hV' t)).congr_deriv ?_
    ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg' t).continuousAt.continuousWithinAt)
      (fun t _ => (hg' t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hg' t).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have h0 := hx0 t ht.le 0
    have h1 := hx0 t ht.le 1
    have h4 := hx0 t ht.le 4
    have h5 := hx0 t ht.le 5
    have e0 := mul_nonneg (sub_nonneg.2 hκ₁) h0
    have e1 := mul_nonneg (sub_nonneg.2 hκ₂) h1
    have e1' := mul_nonneg (mul_nonneg hp.1 hε₂.le) h1
    have e4 := mul_nonneg (sub_nonneg.2 hκ₃) h4
    have e5 := mul_nonneg (sub_nonneg.2 hκ₃) h5
    have k1 := mul_nonneg hκ.le h1
    have k4 := mul_nonneg hκ.le h4
    have k5 := mul_nonneg hκ.le h5
    simp only [hV_def]
    nlinarith
  have hm_bound : ∀ t, 0 ≤ t → m t ≤ V 0 * Real.exp (-(κ * t)) := by
    intro t ht
    have hgt : g t ≤ g 0 := hg_anti Set.self_mem_Ici ht ht |> fun h => by
      exact hg_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    have hmV : m t ≤ V t := by
      simp only [hm_def, hV_def, sum_unobserved]
      have := hx0 t ht 0
      have := hx0 t ht 1
      have := hx0 t ht 4
      have := hx0 t ht 5
      linarith
    have hVt : V t ≤ V 0 * Real.exp (-(κ * t)) := by
      simp only [hg_def, mul_zero, Real.exp_zero, one_mul] at hgt
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    linarith
  have hup : Tendsto (fun t => V 0 * Real.exp (-(κ * t))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
    simpa using h.const_mul (V 0)
  have hm_lim : Tendsto m atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      ((eventually_ge_atTop 0).mono fun t ht => hm_nonneg t ht)
      ((eventually_ge_atTop 0).mono fun t ht => hm_bound t ht)
  refine ⟨fun t => ?_, fun a b hab => ?_, ?_, ?_⟩
  · rw [hc]
    have := hm_nonneg t t.2
    have := hm_le t t.2
    constructor <;> linarith
  · change c a ≤ c b
    rw [hc, hc]
    exact sub_le_sub_left (hm_anti (Set.mem_Ici.2 a.2) (Set.mem_Ici.2 b.2)
      (NNReal.coe_le_coe.2 hab)) 1
  · rw [hc, hm0, sub_self]
  · have hc_lim : Tendsto (fun t => 1 - m t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hm_lim
    exact hc_lim.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)

/-! ### The released infections -/

private lemma releases_isPoissonProcess {T : Matrix (Fin 9) (Fin 9) ℝ} {C₀ : Fin 9 → ℝ}
    (tq : ℝ≥0) (hc : quarantineEfficacy T C₀ tq ∈ Set.Icc 0 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (lam : ℝ≥0)
    (N : ℝ≥0 → Ω → ℕ) (Z : ℕ → Ω → Fin 9)
    (hN : IsPoissonProcess N lam P)
    (hZ_measurable : ∀ i, Measurable (Z i))
    (hZ_independent : iIndepFun Z P)
    (hNZ : IndepFun (fun ω t => N t ω) (fun ω i => Z i ω) P)
    (hZ_law : ∀ i j, P.real {ω | Z i ω = j} = stateDistribution T C₀ tq j) :
    let c := quarantineEfficacy T C₀
    IsPoissonProcess
        (PoissonProcess.thinning N (fun i ω => decide (Z i ω ∈ unobserved)))
        (Real.toNNReal (1 - c tq) * lam) P ∧
      ((Real.toNNReal (1 - c tq) * lam : ℝ≥0) : ℝ) = (1 - c tq) * lam ∧
      (∀ i, P.real {ω | Z i ω ∈ unobserved} = 1 - c tq) ∧
      (0 < 1 - c tq → ∀ i j,
        (ProbabilityTheory.cond P {ω | Z i ω ∈ unobserved}).real {ω | Z i ω = j} =
          if j ∈ unobserved then stateDistribution T C₀ tq j / (1 - c tq) else 0) := by
  intro c
  have hm_nonneg : 0 ≤ 1 - c tq := by have := hc.2; simp only [c]; linarith
  have hm_le : 1 - c tq ≤ 1 := by have := hc.1; simp only [c]; linarith
  have hmeasZ : ∀ i j, MeasurableSet {ω | Z i ω = j} := fun i j =>
    hZ_measurable i (measurableSet_singleton j)
  have hmeasU : ∀ i, MeasurableSet {ω | Z i ω ∈ unobserved} := fun i =>
    hZ_measurable i (MeasurableSet.of_discrete (s := {z : Fin 9 | z ∈ unobserved}))
  have hU : ∀ i, P.real {ω | Z i ω ∈ unobserved} = 1 - c tq := by
    intro i
    have hset : {ω | Z i ω ∈ unobserved} = ⋃ j ∈ unobserved, {ω | Z i ω = j} := by
      ext ω
      simp
    rw [hset, measureReal_biUnion_finset]
    · simp only [c, quarantineEfficacy, sub_sub_cancel]
      exact Finset.sum_congr rfl fun j _ => hZ_law i j
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun ω ha hb => hab (ha.symm.trans hb)
    · exact fun j _ => hmeasZ i j
  refine ⟨?_, ?_, hU, ?_⟩
  · have hp1 : Real.toNNReal (1 - c tq) ≤ 1 := Real.toNNReal_le_one.2 hm_le
    have hdec : Measurable fun z : Fin 9 => decide (z ∈ unobserved) := measurable_of_finite _
    have hmarks : Measurable fun (z : ℕ → Fin 9) (i : ℕ) => decide (z i ∈ unobserved) :=
      Measurable.of_eval fun i => hdec.comp (measurable_pi_apply i)
    refine hN.thinning hp1 (fun i => hdec.comp (hZ_measurable i)) (fun i => ?_)
      (hZ_independent.comp (fun _ z => decide (z ∈ unobserved)) fun _ => hdec)
      (hNZ.comp measurable_id hmarks)
    rw [Real.coe_toNNReal _ hm_nonneg, ← hU i]
    congr 1
    ext ω
    simp
  · rw [NNReal.coe_mul, Real.coe_toNNReal _ hm_nonneg]
  · intro hpos i j
    rw [measureReal_def, cond_apply (hmeasU i), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, hU i]
    split_ifs with hj
    · have hset : {ω | Z i ω ∈ unobserved} ∩ {ω | Z i ω = j} = {ω | Z i ω = j} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
        intro h
        rw [h]
        exact hj
      rw [hset, ← measureReal_def, hZ_law, div_eq_inv_mul]
    · have hset : {ω | Z i ω ∈ unobserved} ∩ {ω | Z i ω = j} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro h h'
        exact hj (h' ▸ h)
      simp [hset]

set_option linter.unusedVariables false in
/-- **Quarantine efficacy and independent Poisson releases.** The single-variant
reproduction number is the next-generation product `β * (b ᵥ* V⁻¹ ⬝ᵥ Π) * S₀`,
which equals `β * (η/ε₂ + 2pξ/γ + 2(1-p)/γ) * S₀` (Eq. (1)).
With positive progression rates `ε₁, ε₂, γ`, detection and fatality probabilities
`p, δ ∈ [0,1]`, and a normalized nonnegative initial distribution supported on
unobserved infection, efficacy lies in `[0,1]`, is nondecreasing, starts at zero,
and tends to one. Positive progression rates are required for eventual escape;
zero rates can trap an unobserved infection.

For each quarantine duration, `Z i` is traveller `i`'s state at release, with the CTMC
marginal law. These measurable marks are independent of one another and of the entire
Poisson arrival path. Keeping exactly the unobserved marks gives a Poisson process of
rate `(1-c(tq)) λ`. Time in this process is measured from the first possible release:
the count at time `s` counts releases by calendar time `tq + s` for arrivals starting
at zero. Thus the fixed quarantine delay translates the thinned arrival process.
Conditional on retained mass being positive, each retained mark has the normalized
restriction of `exp(tq T) C₀` to the unobserved states. No conditional law is asserted
when retained mass is zero. Rates and quarantine durations use `ℝ≥0`.

Source: J. Arino, P.-Y. Boëlle, E. Milliken and S. Portet,
"Risk of COVID-19 variant importation – How useful are travel control measures?",
Infectious Disease Modelling 6 (2021), 875,
https://doi.org/10.1016/j.idm.2021.06.006, Eq. (1), Appendix A.1,
Appendix B.2 (Eqs. (B.3)–(B.6)), and Sections 3.4–3.5. -/
theorem quarantine_efficacy_poisson_releases
    (ε₁ ε₂ γ p δ : ℝ) (β η ξ S₀ : ℝ) (C₀ : Fin 9 → ℝ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hγ : 0 < γ)
    (hp : p ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1)
    (hC₀_nonneg : ∀ j, 0 ≤ C₀ j) (hC₀_sum : ∑ j, C₀ j = 1)
    (hC₀_support : ∀ j, j ∉ unobserved → C₀ j = 0) :
    let T := stageGenerator ε₁ ε₂ γ p δ
    let c := quarantineEfficacy T C₀
    (β * (((infectionWeights η ξ) ᵥ* (nextGenV ε₁ ε₂ γ p δ)⁻¹) ⬝ᵥ initialInfected) * S₀
      = β * (η / ε₂ + 2 * p * ξ / γ + 2 * (1 - p) / γ) * S₀) ∧
    (∀ t : ℝ≥0, c t ∈ Set.Icc 0 1) ∧
    Monotone (fun t : ℝ≥0 => c t) ∧
    c 0 = 0 ∧
    Tendsto (fun t : ℝ≥0 => c t) atTop (𝓝 1) ∧
    (∀ tq : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (lam : ℝ≥0)
      (N : ℝ≥0 → Ω → ℕ) (Z : ℕ → Ω → Fin 9)
      (hN : IsPoissonProcess N lam P)
      (hZ_measurable : ∀ i, Measurable (Z i))
      (hZ_independent : iIndepFun Z P)
      (hNZ : IndepFun (fun ω t => N t ω) (fun ω i => Z i ω) P)
      (hZ_law : ∀ i j, P.real {ω | Z i ω = j} = stateDistribution T C₀ tq j),
      IsPoissonProcess
        (PoissonProcess.thinning N (fun i ω => decide (Z i ω ∈ unobserved)))
        (Real.toNNReal (1 - c tq) * lam) P ∧
      ((Real.toNNReal (1 - c tq) * lam : ℝ≥0) : ℝ) = (1 - c tq) * lam ∧
      (∀ i, P.real {ω | Z i ω ∈ unobserved} = 1 - c tq) ∧
      (0 < 1 - c tq → ∀ i j,
        (ProbabilityTheory.cond P {ω | Z i ω ∈ unobserved}).real {ω | Z i ω = j} =
          if j ∈ unobserved then stateDistribution T C₀ tq j / (1 - c tq) else 0)) := by
  intro T c
  obtain ⟨hIcc, hmono, hzero, hlim⟩ :=
    efficacy_properties hε₁ hε₂ hγ hp hδ hC₀_nonneg hC₀_sum hC₀_support
  refine ⟨reproductionNumber_eq p δ β η ξ S₀ hε₁ hε₂ hγ, hIcc, hmono, hzero, hlim, ?_⟩
  intro tq Ω _ P _ lam N Z hN hZ_measurable hZ_independent hNZ hZ_law
  exact releases_isPoissonProcess tq (hIcc tq) P lam N Z hN hZ_measurable hZ_independent hNZ
    hZ_law

end WantedExt.Biology.QuarantineEfficacyWanted
