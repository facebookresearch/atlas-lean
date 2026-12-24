/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.PhaseTypeSpeciation
public import MathlibExt.LinearAlgebra.Matrix.KronReduction

/-!
# Basic offspring number with phase-type biting dwell times

Adult female mosquitoes alternate between a biting stage, an ovipositing stage and a resting
stage. The time spent biting has a phase-type law `PH(α, A)`: it is the absorption time of a
Markov chain on `n` transient phases with initial law `α` and rate matrix `A`. The probability
`τ = αᵀ (μ I - A)⁻¹ (-A 1)` of leaving the biting stage alive, the expected number `n_G` of
gonotrophic cycles and the basic offspring number `𝒩₀` combine into a threshold for the
population. For admissible parameters (`α` a probability vector; `A` with nonnegative
off-diagonal entries, negative diagonal entries and nonpositive row sums; positive maturation,
death and exit rates), this module proves `0 ≤ τ < 1` and `n_G ≥ 1`, reduces the equilibria of
the model to a scalar equation for the juveniles, and shows two thresholds, with `𝒩₀` taken at
`φ_V = φ` and `φ_J = 0`: with logistic recruitment `φ (1 - J / K) V`, where `φ ≥ 0` and `K > 0`,
an equilibrium with juveniles exists exactly when `𝒩₀ > 1`, and is then unique; with linear
recruitment `φ V`, for any real `φ`, one exists exactly when `𝒩₀ = 1`. The local stability of
the extinction equilibrium is not treated here.

## Conventions

- Vectors are functions `Fin n → ℝ`; `A *ᵥ 1` is the vector of row sums of `A`, so `-(A *ᵥ 1)`
  is the vector of exit rates.
- Admissibility uses `IsStochasticVector` (for `α`) and `IsTransientSubgenerator` (for `A`)
  from `Domains.Biology.Phylogenetics.PhaseTypeSpeciation`.
- An equilibrium *with juveniles* has `J > 0` and all components nonnegative; it is the
  positive equilibrium of the model.

## References

* [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling framework
  for incorporating heterogeneous mosquito biting into transmission models*][dahlin2025once]
  (not read; unverified).
-/

public section

open Matrix
open WantedExt.Biology.PhaseTypeSpeciationWanted (IsStochasticVector IsTransientSubgenerator)

namespace Domains.Biology.PopulationDynamics.PhaseTypeGonotrophicCycle

/-- **Parameters of the phase-type gonotrophic cycle model.** For a number $n$ of biting phases,
the parameters are the initial law $\vec\alpha$ of the biting phases, the rate matrix $A$ of the
biting stage, the maturation rate $\rho_J$ of juveniles, the death rates $\mu_J$ of juveniles and
$\mu$ of adults, and the rates $\gamma_V$ and $\gamma_R$ of leaving oviposition and rest.

Source: as defined on the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
structure Params (n : ℕ) where
  /-- The initial law $\vec\alpha$ of the biting phases. -/
  initial : Fin n → ℝ
  /-- The rate matrix $A$ of the biting stage. -/
  rates : Matrix (Fin n) (Fin n) ℝ
  /-- The maturation rate $\rho_J$ of juveniles. -/
  maturation : ℝ
  /-- The death rate $\mu_J$ of juveniles. -/
  juvenileDeath : ℝ
  /-- The death rate $\mu$ of adults. -/
  adultDeath : ℝ
  /-- The rate $\gamma_V$ of leaving oviposition. -/
  ovipositionExit : ℝ
  /-- The rate $\gamma_R$ of leaving rest. -/
  restExit : ℝ

namespace Params

variable {n : ℕ} (P : Params n)

/-- **Admissible parameters.** Parameters of the phase-type gonotrophic cycle model, with initial
law $\vec\alpha$ and rate matrix $A$ of the biting stage, maturation rate $\rho_J$, death rates
$\mu_J$ and $\mu$, and exit rates $\gamma_V$ and $\gamma_R$, are admissible when $\vec\alpha$ is
a probability vector, $A$ has nonnegative off-diagonal entries, negative diagonal entries and
nonpositive row sums, and $\rho_J, \mu_J, \mu, \gamma_V, \gamma_R > 0$.

Source: as defined on the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
structure Admissible : Prop where
  isStochasticVector_initial : IsStochasticVector P.initial
  isTransientSubgenerator_rates : IsTransientSubgenerator P.rates
  maturation_pos : 0 < P.maturation
  juvenileDeath_pos : 0 < P.juvenileDeath
  adultDeath_pos : 0 < P.adultDeath
  ovipositionExit_pos : 0 < P.ovipositionExit
  restExit_pos : 0 < P.restExit

/-- **Probability of leaving the biting stage alive.** For parameters of the phase-type
gonotrophic cycle model, with initial law $\vec\alpha$ and rate matrix $A$ of the biting stage
and adult death rate $\mu$, the number $\tau = \vec\alpha^{T}(\mu I - A)^{-1}(-A\vec 1)$. Reading
the inverse of a singular matrix as $0$ is introduced here.

Source: as defined on the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
noncomputable def survival : ℝ :=
  P.initial ⬝ᵥ ((P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.rates)⁻¹ *ᵥ
    -(P.rates *ᵥ fun _ ↦ 1))

/-- **Expected number of gonotrophic cycles.** For parameters of the phase-type gonotrophic
cycle model, with adult death rate $\mu$, exit rates $\gamma_V$ and $\gamma_R$ of oviposition and
rest, and probability $\tau$ of leaving the biting stage alive, the number

$$n_G = \left(1 - \tau\,\frac{\gamma_V}{\mu + \gamma_V}\,\frac{\gamma_R}{\mu + \gamma_R}
\right)^{-1}.$$

Reading the inverse of $0$ as $0$ is introduced here.

Source: as defined on the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
noncomputable def cycles : ℝ :=
  (1 - P.survival * (P.ovipositionExit / (P.adultDeath + P.ovipositionExit)) *
    (P.restExit / (P.adultDeath + P.restExit)))⁻¹

-- Unfolds the unexposed definition, for the tests.
theorem cycles_eq : P.cycles = (1 - P.survival *
    (P.ovipositionExit / (P.adultDeath + P.ovipositionExit)) *
      (P.restExit / (P.adultDeath + P.restExit)))⁻¹ := by
  rw [cycles]

/-- **Basic offspring number.** For parameters of the phase-type gonotrophic cycle model, with
maturation rate $\rho_J$, juvenile death rate $\mu_J$, adult death rate $\mu$, exit rate
$\gamma_V$ of oviposition, probability $\tau$ of leaving the biting stage alive and expected
number $n_G$ of gonotrophic cycles, and numbers $\phi_V$ and $\phi_J$ (the partial derivatives
of the recruitment in $V$ and $J$ at the extinction state), the number

$$\mathcal N_0 = \tau \times \frac{\phi_V}{\mu + \gamma_V} \times
\frac{\rho_J}{\rho_J + \mu_J - \phi_J} \times n_G.$$

Taking $\phi_V$ and $\phi_J$ as numbers is introduced here, and so is reading a quotient with zero
denominator as $0$.

Source: as defined on the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
noncomputable def offspringNumber (φV φJ : ℝ) : ℝ :=
  P.survival * (φV / (P.adultDeath + P.ovipositionExit)) *
    (P.maturation / (P.maturation + P.juvenileDeath - φJ)) * P.cycles

/-- **Vector field of the phase-type gonotrophic cycle model.** For parameters of the model, with
initial law $\vec\alpha$ and rate matrix $A$ of the biting stage, maturation rate $\rho_J$, death
rates $\mu_J$ and $\mu$, exit rates $\gamma_V$ and $\gamma_R$, and a recruitment function
$\varphi(V, J)$, the right-hand side at juveniles $J$, biting adults $\vec B$, ovipositing adults
$V$ and resting adults $R$:

$$\begin{aligned}
\dot J &= \varphi(V, J) - (\rho_J + \mu_J) J, &
\dot{\vec B} &= (\rho_J J + \gamma_R R)\,\vec\alpha + A^{T}\vec B - \mu \vec B,\\
\dot V &= -(A\vec 1)^{T}\vec B - (\gamma_V + \mu) V, &
\dot R &= \gamma_V V - (\gamma_R + \mu) R.
\end{aligned}$$

Source: as defined on the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
noncomputable def field (φ : ℝ → ℝ → ℝ) (J : ℝ) (B : Fin n → ℝ) (V R : ℝ) :
    ℝ × (Fin n → ℝ) × ℝ × ℝ :=
  (φ V J - (P.maturation + P.juvenileDeath) * J,
    (P.maturation * J + P.restExit * R) • P.initial + P.ratesᵀ *ᵥ B - P.adultDeath • B,
    -((P.rates *ᵥ fun _ ↦ 1) ⬝ᵥ B) - (P.ovipositionExit + P.adultDeath) * V,
    P.ovipositionExit * V - (P.restExit + P.adultDeath) * R)

/-- **Positive equilibria of the phase-type gonotrophic cycle model.** For parameters of the model
and a recruitment function $\varphi(V, J)$, a state with juveniles $J$, biting adults $\vec B$,
ovipositing adults $V$ and resting adults $R$ is a positive equilibrium when the vector field
vanishes there, $J > 0$ and $\vec B$, $V$ and $R$ are nonnegative. Reading positivity as $J > 0$
with the other components nonnegative is introduced here.

Source: as defined on the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
def IsPositiveEquilibrium (φ : ℝ → ℝ → ℝ) (J : ℝ) (B : Fin n → ℝ) (V R : ℝ) : Prop :=
  P.field φ J B V R = 0 ∧ 0 < J ∧ (∀ i, 0 ≤ B i) ∧ 0 ≤ V ∧ 0 ≤ R

namespace Admissible

variable {P}
variable (hP : P.Admissible)
include hP

-- The matrix `μ I - Aᵀ` is a nonsingular M-matrix: a Z-matrix with positive column sums.
theorem isNonsingularMMatrix_transpose :
    (P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.ratesᵀ).IsNonsingularMMatrix := by
  obtain ⟨hoff, -, hrow⟩ := hP.isTransientSubgenerator_rates
  have hZ : (P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.ratesᵀ).IsZMatrix := by
    intro i j hij
    simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hoff j i (Ne.symm hij)]
  have hcol : ∀ j, P.adultDeath ≤
      ∑ i, (P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.ratesᵀ) i j := by
    intro j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Finset.sum_sub_distrib, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith [hrow j]
  exact hZ.isNonsingularMMatrix_of_reach (fun j ↦ hP.adultDeath_pos.le.trans (hcol j))
    fun k ↦ ⟨k, Relation.ReflTransGen.refl, hP.adultDeath_pos.trans_le (hcol k)⟩

-- The matrix `μ I - A` is a nonsingular M-matrix too.
theorem isNonsingularMMatrix :
    (P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.rates).IsNonsingularMMatrix := by
  have h := hP.isNonsingularMMatrix_transpose
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · have := h.1 j i (Ne.symm hij)
    simpa [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hij), Matrix.one_apply_ne hij]
      using this
  · rw [← Matrix.isHurwitz_transpose_iff]
    convert h.2 using 1
    simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]

-- The exit rates `-(A 1)` are nonnegative.
theorem exitRate_nonneg (j : Fin n) : 0 ≤ (-(P.rates *ᵥ fun _ ↦ (1 : ℝ))) j := by
  obtain ⟨-, -, hrow⟩ := hP.isTransientSubgenerator_rates
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, mul_one]
  linarith [hrow j]

end Admissible

/-- **Bounds on the probability of leaving the biting stage alive.** For admissible parameters of
the phase-type gonotrophic cycle model, with initial law $\vec\alpha$ (a probability vector) and
rate matrix $A$ (nonnegative off-diagonal entries, negative diagonal entries, nonpositive row
sums) of the biting stage, adult death rate $\mu > 0$ and positive maturation, juvenile death and
exit rates, the probability $\tau = \vec\alpha^{T}(\mu I - A)^{-1}(-A\vec 1)$ of leaving the
biting stage alive satisfies $0 \le \tau < 1$.

Source: Derived here from the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
theorem survival_mem_Ico (hP : P.Admissible) : P.survival ∈ Set.Ico 0 1 := by
  have hN := hP.isNonsingularMMatrix
  obtain ⟨hα0, hα1⟩ := hP.isStochasticVector_initial
  obtain ⟨hoff, hdiag, -⟩ := hP.isTransientSubgenerator_rates
  set N := P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.rates with hN_def
  have hu : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).1 hN.isUnit
  set e : Fin n → ℝ := -(P.rates *ᵥ fun _ ↦ 1) with he_def
  set x : Fin n → ℝ := N⁻¹ *ᵥ fun _ ↦ 1 with hx_def
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ by
    simp only [hx_def, Matrix.mulVec, dotProduct, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ hN.inv_nonneg i j
  have hNx : N *ᵥ x = fun _ ↦ 1 := by
    rw [hx_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  -- Each entry of `x = N⁻¹ 1` is positive.
  have hxpos : ∀ i, 0 < x i := by
    intro i
    have h := congrFun hNx i
    simp only [Matrix.mulVec, dotProduct] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have hrest : ∑ k ∈ Finset.univ.erase i, N i k * x k ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonpos_of_nonneg
        (hN.1 i k (Finset.ne_of_mem_erase hk).symm) (hx0 k)
    have hNii : 0 < N i i := by
      simp only [hN_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      linarith [hdiag i, hP.adultDeath_pos]
    by_contra hxi
    have := mul_nonpos_of_nonneg_of_nonpos hNii.le (not_lt.1 hxi)
    linarith
  -- `N⁻¹ e = 1 - μ x`, so `τ = 1 - μ (α ⬝ᵥ x)`.
  have hNe : N⁻¹ *ᵥ e = (fun _ ↦ 1) - P.adultDeath • x := by
    have h1 : e = N *ᵥ (fun _ ↦ 1) - P.adultDeath • (fun _ ↦ (1 : ℝ)) := by
      rw [hN_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he_def]
      abel
    rw [h1, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec, Matrix.mulVec_smul]
  have hτ : P.survival = 1 - P.adultDeath * (P.initial ⬝ᵥ x) := by
    rw [survival, ← hN_def, ← he_def, hNe, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, mul_one, hα1]
  have hαx : 0 < P.initial ⬝ᵥ x := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < P.initial i := by
      by_contra h
      push Not at h
      have : ∑ i, P.initial i ≤ 0 := Finset.sum_nonpos fun i _ ↦ h i
      linarith
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hα0 j) (hx0 j))
      ⟨i, Finset.mem_univ i, mul_pos hi (hxpos i)⟩
  refine ⟨?_, ?_⟩
  · simp only [survival, ← hN_def, ← he_def, dotProduct, Matrix.mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα0 i) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hN.inv_nonneg i j) (hP.exitRate_nonneg j))
  · rw [hτ]
    linarith [mul_pos hP.adultDeath_pos hαx]

/-- **At least one gonotrophic cycle.** For admissible parameters of the phase-type gonotrophic
cycle model, with initial law $\vec\alpha$ (a probability vector) and rate matrix $A$ (nonnegative
off-diagonal entries, negative diagonal entries, nonpositive row sums) of the biting stage, adult
death rate $\mu > 0$, exit rates $\gamma_V, \gamma_R > 0$ and positive maturation and juvenile
death rates, the expected number
$n_G = (1 - \tau\,\gamma_V/(\mu + \gamma_V)\,\gamma_R/(\mu + \gamma_R))^{-1}$ of gonotrophic
cycles, with $\tau$ the probability of leaving the biting stage alive, satisfies $n_G \ge 1$; the
quantity inverted lies in $(0, 1]$.

Source: Derived here from the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
theorem one_le_cycles (hP : P.Admissible) : 1 ≤ P.cycles := by
  obtain ⟨hτ0, hτ1⟩ := P.survival_mem_Ico hP
  have hμ := hP.adultDeath_pos
  have hV := hP.ovipositionExit_pos
  have hR := hP.restExit_pos
  have hcV : P.ovipositionExit / (P.adultDeath + P.ovipositionExit) < 1 :=
    (div_lt_one (by linarith)).2 (by linarith)
  have hcR : P.restExit / (P.adultDeath + P.restExit) < 1 :=
    (div_lt_one (by linarith)).2 (by linarith)
  have hcV0 : 0 ≤ P.ovipositionExit / (P.adultDeath + P.ovipositionExit) := by positivity
  have hcR0 : 0 ≤ P.restExit / (P.adultDeath + P.restExit) := by positivity
  have hprod : P.survival * (P.ovipositionExit / (P.adultDeath + P.ovipositionExit)) *
      (P.restExit / (P.adultDeath + P.restExit)) < 1 := by
    have h1 : P.survival * (P.ovipositionExit / (P.adultDeath + P.ovipositionExit)) < 1 := by
      nlinarith
    nlinarith [mul_nonneg hτ0 hcV0]
  have hprod0 : 0 ≤ P.survival * (P.ovipositionExit / (P.adultDeath + P.ovipositionExit)) *
      (P.restExit / (P.adultDeath + P.restExit)) := by positivity
  exact one_le_inv₀ (by linarith) |>.2 (by linarith)

-- The probability of leaving the biting stage alive, written with `(μ I - Aᵀ)⁻¹`.
theorem survival_eq : P.survival = -(P.rates *ᵥ fun _ ↦ 1) ⬝ᵥ
    ((P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.ratesᵀ)⁻¹ *ᵥ P.initial) := by
  have hT : P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.rates =
      (P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.ratesᵀ)ᵀ := by
    simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  rw [survival, hT, ← Matrix.transpose_nonsing_inv, Matrix.mulVec_transpose, dotProduct_comm,
    ← Matrix.dotProduct_mulVec]

namespace Admissible

variable {P}
variable (hP : P.Admissible)
include hP

-- The quantity inverted in `n_G` is positive.
theorem cycles_denom_pos : 0 < 1 - P.survival *
    (P.ovipositionExit / (P.adultDeath + P.ovipositionExit)) *
      (P.restExit / (P.adultDeath + P.restExit)) := by
  obtain ⟨hτ0, hτ1⟩ := P.survival_mem_Ico hP
  have hμ := hP.adultDeath_pos
  have hV := hP.ovipositionExit_pos
  have hR := hP.restExit_pos
  have hcV : P.ovipositionExit / (P.adultDeath + P.ovipositionExit) < 1 :=
    (div_lt_one (by linarith)).2 (by linarith)
  have hcR : P.restExit / (P.adultDeath + P.restExit) < 1 :=
    (div_lt_one (by linarith)).2 (by linarith)
  have hcV0 : 0 ≤ P.ovipositionExit / (P.adultDeath + P.ovipositionExit) := by positivity
  have hcR0 : 0 ≤ P.restExit / (P.adultDeath + P.restExit) := by positivity
  have h1 : P.survival * (P.ovipositionExit / (P.adultDeath + P.ovipositionExit)) < 1 := by
    nlinarith
  nlinarith [mul_nonneg hτ0 hcV0]

-- A state is a positive equilibrium exactly when `J > 0`, the adult classes are slaved to `J`
-- and the recruitment balances the juvenile losses.
theorem isPositiveEquilibrium_iff {φ : ℝ → ℝ → ℝ} {J : ℝ} {B : Fin n → ℝ} {V R : ℝ} :
    P.IsPositiveEquilibrium φ J B V R ↔ 0 < J ∧
      V = P.survival * P.maturation * P.cycles * J / (P.ovipositionExit + P.adultDeath) ∧
      R = P.ovipositionExit * V / (P.restExit + P.adultDeath) ∧
      B = (P.maturation * J + P.restExit * R) •
        ((P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.ratesᵀ)⁻¹ *ᵥ P.initial) ∧
      φ V J = (P.maturation + P.juvenileDeath) * J := by
  have hM := hP.isNonsingularMMatrix_transpose
  have hτ := P.survival_eq
  set M := P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.ratesᵀ with hM_def
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
  obtain ⟨hτ0, -⟩ := P.survival_mem_Ico hP
  have hq := hP.cycles_denom_pos
  have hμ := hP.adultDeath_pos
  have hV := hP.ovipositionExit_pos
  have hR := hP.restExit_pos
  have hρ := hP.maturation_pos
  have hw : ∀ i, 0 ≤ (M⁻¹ *ᵥ P.initial) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hM.inv_nonneg i j) (hP.isStochasticVector_initial.1 j)
  have hMB : ∀ C : Fin n → ℝ, M *ᵥ C = P.adultDeath • C - P.ratesᵀ *ᵥ C := fun C ↦ by
    rw [hM_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  -- The biting adults solve a linear system.
  have hBiff : ∀ c : ℝ, c • P.initial + P.ratesᵀ *ᵥ B - P.adultDeath • B = 0 ↔
      B = c • (M⁻¹ *ᵥ P.initial) := by
    intro c
    constructor
    · intro h
      have h' : M *ᵥ B = c • P.initial := by
        rw [hMB, ← sub_eq_zero, show P.adultDeath • B - P.ratesᵀ *ᵥ B - c • P.initial =
          -(c • P.initial + P.ratesᵀ *ᵥ B - P.adultDeath • B) by abel, h, neg_zero]
      rw [← Matrix.mulVec_smul, ← h', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
        Matrix.one_mulVec]
    · intro h
      have h' : M *ᵥ B = c • P.initial := by
        rw [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
          Matrix.one_mulVec]
      rw [hMB] at h'
      rw [show c • P.initial + P.ratesᵀ *ᵥ B - P.adultDeath • B =
        c • P.initial - (P.adultDeath • B - P.ratesᵀ *ᵥ B) by abel, h', sub_self]
  -- The ovipositing adults, once the biting adults are known.
  have hdot : ∀ c : ℝ, -((P.rates *ᵥ fun _ ↦ 1) ⬝ᵥ (c • (M⁻¹ *ᵥ P.initial))) =
      c * P.survival := by
    intro c
    rw [dotProduct_smul, smul_eq_mul, hτ, neg_dotProduct]
    ring
  have hfield : P.field φ J B V R = 0 ↔
      φ V J - (P.maturation + P.juvenileDeath) * J = 0 ∧
      B = (P.maturation * J + P.restExit * R) • (M⁻¹ *ᵥ P.initial) ∧
      -((P.rates *ᵥ fun _ ↦ 1) ⬝ᵥ B) - (P.ovipositionExit + P.adultDeath) * V = 0 ∧
      P.ovipositionExit * V - (P.restExit + P.adultDeath) * R = 0 := by
    rw [field, ← hBiff]
    simp only [Prod.mk_eq_zero]
  -- `n_G` times its denominator, cleared of fractions.
  have hcyc : P.cycles * ((P.adultDeath + P.ovipositionExit) * (P.adultDeath + P.restExit) -
      P.survival * P.ovipositionExit * P.restExit) =
        (P.adultDeath + P.ovipositionExit) * (P.adultDeath + P.restExit) := by
    have hD : (P.adultDeath + P.ovipositionExit) * (P.adultDeath + P.restExit) -
        P.survival * P.ovipositionExit * P.restExit =
        (1 - P.survival * (P.ovipositionExit / (P.adultDeath + P.ovipositionExit)) *
          (P.restExit / (P.adultDeath + P.restExit))) *
        ((P.adultDeath + P.ovipositionExit) * (P.adultDeath + P.restExit)) := by
      field_simp
    rw [hD, ← mul_assoc, cycles, inv_mul_cancel₀ hq.ne', one_mul]
  have hγR : 0 < P.restExit + P.adultDeath := by linarith
  have hγV : 0 < P.ovipositionExit + P.adultDeath := by linarith
  constructor
  · rintro ⟨hf, hJ, -, -, -⟩
    obtain ⟨e1, e2, e3, e4⟩ := hfield.1 hf
    rw [e2, hdot] at e3
    have e3' : (P.maturation * J + P.restExit * R) * P.survival =
        (P.ovipositionExit + P.adultDeath) * V := by linarith
    have e4' : (P.restExit + P.adultDeath) * R = P.ovipositionExit * V := by linarith
    have hRv : R = P.ovipositionExit * V / (P.restExit + P.adultDeath) := by
      rw [eq_div_iff hγR.ne']
      linarith
    have key : V * (P.ovipositionExit + P.adultDeath) * (P.restExit + P.adultDeath) =
        P.survival * P.maturation * P.cycles * J * (P.restExit + P.adultDeath) := by
      linear_combination (-(P.cycles * (P.restExit + P.adultDeath))) * e3' +
        (P.cycles * P.restExit * P.survival) * e4' - V * hcyc
    refine ⟨hJ, ?_, hRv, e2, by linarith⟩
    rw [eq_div_iff hγV.ne']
    exact mul_right_cancel₀ hγR.ne' key
  · rintro ⟨hJ, hVv, hRv, hBv, he⟩
    have hV0 : 0 ≤ V := by rw [hVv]; have := P.one_le_cycles hP; positivity
    have hR0 : 0 ≤ R := by rw [hRv]; positivity
    have hVe : V * (P.ovipositionExit + P.adultDeath) =
        P.survival * P.maturation * P.cycles * J := by
      rw [hVv]
      field_simp
    have hRe : (P.restExit + P.adultDeath) * R = P.ovipositionExit * V := by
      rw [hRv]
      field_simp
    refine ⟨hfield.2 ⟨by linarith, hBv, ?_, by linarith⟩, hJ, ?_, hV0, hR0⟩
    · rw [hBv, hdot]
      have hcyc0 : 0 < P.cycles := lt_of_lt_of_le one_pos (P.one_le_cycles hP)
      have hX : P.cycles * ((P.restExit + P.adultDeath) *
          ((P.maturation * J + P.restExit * R) * P.survival -
            (P.ovipositionExit + P.adultDeath) * V)) = 0 := by
        linear_combination (P.cycles * P.restExit * P.survival) * hRe - V * hcyc -
          (P.restExit + P.adultDeath) * hVe
      rcases mul_eq_zero.1 hX with h | h
      · exact absurd h hcyc0.ne'
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hγR.ne'
        · linarith
    · intro i
      rw [hBv]
      exact mul_nonneg (by positivity) (hw i)

end Admissible

-- The basic offspring number with `φ_J = 0`, as one quotient.
theorem offspringNumber_zero_eq (hP : P.Admissible) (φ₀ : ℝ) :
    P.offspringNumber φ₀ 0 = P.survival * φ₀ * P.maturation * P.cycles /
      ((P.maturation + P.juvenileDeath) * (P.adultDeath + P.ovipositionExit)) := by
  have hμ := hP.adultDeath_pos
  have hV := hP.ovipositionExit_pos
  have hρ := hP.maturation_pos
  have hJ := hP.juvenileDeath_pos
  rw [offspringNumber, sub_zero]
  field_simp

/-- **Positive equilibrium under logistic recruitment.** For admissible parameters of the
phase-type gonotrophic cycle model, with initial law $\vec\alpha$ (a probability vector) and rate
matrix $A$ (nonnegative off-diagonal entries, negative diagonal entries, nonpositive row sums) of
the biting stage and rates $\rho_J, \mu_J, \mu, \gamma_V, \gamma_R > 0$, take the logistic
recruitment $\varphi(V, J) = \phi(1 - J/K_J)V$ with $\phi \ge 0$ and carrying capacity
$K_J > 0$, so that $\phi_V = \phi$ and $\phi_J = 0$. Then the model has a positive equilibrium
(juveniles $J > 0$, the other components nonnegative) if and only if the basic offspring number
$\mathcal N_0$ exceeds $1$; every positive equilibrium has $J = K_J(1 - 1/\mathcal N_0)$, and any
two positive equilibria are equal, so the positive equilibrium is unique. Allowing $\phi = 0$ is
derived here.

Source: as stated on the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
theorem exists_isPositiveEquilibrium_logistic_iff (hP : P.Admissible) {φ₀ K : ℝ}
    (hφ : 0 ≤ φ₀) (hK : 0 < K) :
    ((∃ J B V R, P.IsPositiveEquilibrium (fun V J ↦ φ₀ * (1 - J / K) * V) J B V R) ↔
        1 < P.offspringNumber φ₀ 0) ∧
      (∀ J B V R, P.IsPositiveEquilibrium (fun V J ↦ φ₀ * (1 - J / K) * V) J B V R →
        J = K * (1 - 1 / P.offspringNumber φ₀ 0)) ∧
      ∀ J B V R J' B' V' R',
        P.IsPositiveEquilibrium (fun V J ↦ φ₀ * (1 - J / K) * V) J B V R →
        P.IsPositiveEquilibrium (fun V J ↦ φ₀ * (1 - J / K) * V) J' B' V' R' →
          J = J' ∧ B = B' ∧ V = V' ∧ R = R' := by
  have hμ := hP.adultDeath_pos
  have hγV := hP.ovipositionExit_pos
  have hρ := hP.maturation_pos
  have hμJ := hP.juvenileDeath_pos
  obtain ⟨hτ0, -⟩ := P.survival_mem_Ico hP
  have hcyc := P.one_le_cycles hP
  have hN := P.offspringNumber_zero_eq hP φ₀
  have hN0 : 0 ≤ P.offspringNumber φ₀ 0 := by rw [hN]; positivity
  -- The recruitment balance at the slaved adult classes, in terms of `𝒩₀`.
  have hexpr : ∀ J, φ₀ * (1 - J / K) * (P.survival * P.maturation * P.cycles * J /
      (P.ovipositionExit + P.adultDeath)) =
        (1 - J / K) * P.offspringNumber φ₀ 0 * ((P.maturation + P.juvenileDeath) * J) := by
    intro J
    rw [hN]
    field_simp
    ring
  -- At a positive equilibrium, `(1 - J/K) 𝒩₀ = 1`.
  have hbal : ∀ J B V R,
      P.IsPositiveEquilibrium (fun V J ↦ φ₀ * (1 - J / K) * V) J B V R →
        0 < J ∧ (1 - J / K) * P.offspringNumber φ₀ 0 = 1 := by
    intro J B V R h
    obtain ⟨hJ, hVv, -, -, he⟩ := hP.isPositiveEquilibrium_iff.1 h
    rw [hVv, hexpr] at he
    have hpos : 0 < (P.maturation + P.juvenileDeath) * J := by positivity
    refine ⟨hJ, ?_⟩
    have := mul_right_cancel₀ hpos.ne' (he.trans (one_mul _).symm)
    exact this
  have hJform : ∀ J B V R,
      P.IsPositiveEquilibrium (fun V J ↦ φ₀ * (1 - J / K) * V) J B V R →
        J = K * (1 - 1 / P.offspringNumber φ₀ 0) := by
    intro J B V R h
    obtain ⟨-, hb⟩ := hbal J B V R h
    have hNpos : P.offspringNumber φ₀ 0 ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at hb
      exact zero_ne_one hb
    have hK0 : K ≠ 0 := hK.ne'
    have hb' : J * P.offspringNumber φ₀ 0 = K * (P.offspringNumber φ₀ 0 - 1) := by
      have h := hb
      field_simp at h
      linarith
    field_simp
    linarith [hb']
  refine ⟨⟨fun ⟨J, B, V, R, h⟩ ↦ ?_, fun hN1 ↦ ?_⟩, hJform,
    fun J B V R J' B' V' R' h h' ↦ ?_⟩
  · obtain ⟨hJ, hb⟩ := hbal J B V R h
    have hJK : 0 < J / K := div_pos hJ hK
    have hNpos : 0 < P.offspringNumber φ₀ 0 := by
      rcases hN0.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at hb
        exact absurd hb zero_ne_one
      · exact h0
    nlinarith [mul_pos hJK hNpos]
  · set N := P.offspringNumber φ₀ 0 with hN_def
    have hNpos : 0 < N := one_pos.trans hN1
    set J := K * (1 - 1 / N) with hJ_def
    have hJ : 0 < J := mul_pos hK (by rw [sub_pos, div_lt_one hNpos]; exact hN1)
    set V := P.survival * P.maturation * P.cycles * J / (P.ovipositionExit + P.adultDeath)
    set R := P.ovipositionExit * V / (P.restExit + P.adultDeath)
    refine ⟨J, (P.maturation * J + P.restExit * R) •
      ((P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.ratesᵀ)⁻¹ *ᵥ P.initial), V, R,
      hP.isPositiveEquilibrium_iff.2 ⟨hJ, rfl, rfl, rfl, ?_⟩⟩
    rw [hexpr]
    have h1 : (1 - J / K) * N = 1 := by
      rw [hJ_def]
      field_simp
      ring
    rw [h1, one_mul]
  · obtain ⟨-, hV, hR, hB, -⟩ := hP.isPositiveEquilibrium_iff.1 h
    obtain ⟨-, hV', hR', hB', -⟩ := hP.isPositiveEquilibrium_iff.1 h'
    have hJJ : J = J' := (hJform J B V R h).trans (hJform J' B' V' R' h').symm
    subst hJJ
    have hVV : V = V' := hV.trans hV'.symm
    subst hVV
    have hRR : R = R' := hR.trans hR'.symm
    subst hRR
    exact ⟨rfl, hB.trans hB'.symm, rfl, rfl⟩

/-- **Positive equilibria under linear recruitment.** For admissible parameters of the phase-type
gonotrophic cycle model, with initial law $\vec\alpha$ (a probability vector) and rate matrix $A$
(nonnegative off-diagonal entries, negative diagonal entries, nonpositive row sums) of the biting
stage and rates $\rho_J, \mu_J, \mu, \gamma_V, \gamma_R > 0$, take the linear recruitment
$\varphi(V, J) = \phi V$, so that $\phi_V = \phi$ and $\phi_J = 0$. Then the model has a positive
equilibrium (juveniles $J > 0$, the other components nonnegative) if and only if the basic
offspring number $\mathcal N_0$ equals $1$: this is the degenerate case. The converse direction is
derived here.

Source: as stated on the repository page
[Basic offspring number with phase-type biting dwell times](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/spatial-and-managed-populations/phase-type-gonotrophic-cycle-models/basic-offspring-number-with-phase-type-biting-dwell-times.md),
which credits [K. J. Dahlin, M. A. Robert and L. M. Childs, *Once bitten, twice shy: a modeling
framework for incorporating heterogeneous mosquito biting into transmission models* (Eqs.
(1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2)][dahlin2025once] (not read; unverified). -/
theorem exists_isPositiveEquilibrium_linear_iff (hP : P.Admissible) (φ₀ : ℝ) :
    (∃ J B V R, P.IsPositiveEquilibrium (fun V _ ↦ φ₀ * V) J B V R) ↔
      P.offspringNumber φ₀ 0 = 1 := by
  have hμ := hP.adultDeath_pos
  have hγV := hP.ovipositionExit_pos
  have hρ := hP.maturation_pos
  have hμJ := hP.juvenileDeath_pos
  have hN := P.offspringNumber_zero_eq hP φ₀
  have hexpr : ∀ J, φ₀ * (P.survival * P.maturation * P.cycles * J /
      (P.ovipositionExit + P.adultDeath)) =
        P.offspringNumber φ₀ 0 * ((P.maturation + P.juvenileDeath) * J) := by
    intro J
    rw [hN]
    field_simp
    ring
  constructor
  · rintro ⟨J, B, V, R, h⟩
    obtain ⟨hJ, hVv, -, -, he⟩ := hP.isPositiveEquilibrium_iff.1 h
    rw [hVv, hexpr] at he
    have hpos : 0 < (P.maturation + P.juvenileDeath) * J := by positivity
    exact mul_right_cancel₀ hpos.ne' (he.trans (one_mul _).symm)
  · intro h1
    set V := P.survival * P.maturation * P.cycles * 1 / (P.ovipositionExit + P.adultDeath)
    set R := P.ovipositionExit * V / (P.restExit + P.adultDeath)
    refine ⟨1, (P.maturation * 1 + P.restExit * R) •
      ((P.adultDeath • (1 : Matrix (Fin n) (Fin n) ℝ) - P.ratesᵀ)⁻¹ *ᵥ P.initial), V, R,
      hP.isPositiveEquilibrium_iff.2 ⟨one_pos, rfl, rfl, rfl, ?_⟩⟩
    rw [hexpr, h1, one_mul]

end Params

end Domains.Biology.PopulationDynamics.PhaseTypeGonotrophicCycle
