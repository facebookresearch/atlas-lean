/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Basic reproduction number of an SISI model with vaccination and reinfection

Yong, Hoseana and Owen (arXiv:2309.00219v1, Section 2, Eq. (2)) split a population into
susceptibles `S` (neither vaccinated with the fourth dose nor infected by the new variant),
primary infections `I₁`, protected susceptibles `S₁` (vaccinated or recovered) and reinfections
`I₂`. With `I = I₁ + I₂` and `γ = μ + μ' + α`,

  `S' = (1 - υ) Λ - μ S - β S I`,   `I₁' = β S I - γ I₁`,
  `S₁' = υ Λ + α I - μ S₁ - δ β S₁ I`,   `I₂' = δ β S₁ I - γ I₂`,

with recruitment `Λ`, vaccinated fraction `υ` of recruits, natural and disease death rates `μ`
and `μ'`, recovery rate `α`, transmission rate `β` and susceptibility factor `δ` of `S₁` (the
vaccine efficacy is `1 - δ`). States are functions `Fin 2 ⊕ Fin 2 → ℝ` ordered
`(I₁, I₂ | S, S₁)`, infected classes first, with the sup norm; a forward solution is a curve
with derivative `field P (x t)` at every `t ≥ 0` (`MathlibExt.Analysis.ODE.IsForwardSolution`).

## Main definitions

* `Params`, `Params.Valid`, `Params.exitRate`: the parameters, their admissible ranges and
  `γ = μ + μ' + α`.
* `infected`, `totalPopulation`, `field`, `invariantRegion`: `I`, `N`, the model and the region
  `Ω` of states with nonnegative entries and `N ≤ Λ / μ`.
* `dfe`, `reproductionNumber`: the disease-free equilibrium `e⁽⁰⁾` and `R₀`.
* `newInfections`, `transitions`, `couplingBlock`, `uninfectedBlock`, `dfeJacobian`: the
  matrices `F`, `V`, `C`, `D` and the Jacobian `[[F - V, 0], [C, D]]` at `e⁽⁰⁾`.
* `quadA`, `quadB`, `quadC`, `endemicState`, `endemicLevel`: the coefficients of the endemic
  quadratic, the equilibrium with a given infected level, and the endemic level `I⁽¹⁾`.

## Main results

The results below assume admissible parameters (`Params.Valid`: `μ > 0`, `0 ≤ δ ≤ 1`,
`0 ≤ υ ≤ 1` and `Λ, μ', α, β ≥ 0`), except `sum_field`, `field_infected`,
`isForwardSolution_unique`, `hasFDerivAt_field_dfe` and `reproductionNumber_eq_mul`, which hold
for all parameters.

* Theorem 1. `exists_isForwardSolution`, `isForwardSolution_unique`: every state with
  nonnegative entries starts a forward solution, and forward solutions with the same initial
  state agree at all times `t ≥ 0`. `nonneg_of_isForwardSolution`, `totalPopulation_le`,
  `norm_le_of_isForwardSolution`, `mem_invariantRegion`: along a forward solution from a
  state with nonnegative entries, the entries stay nonnegative,
  `N(t) ≤ Λ/μ + (N(0) - Λ/μ) e^{-μ t}`, `‖x(t)‖ ≤ max (N(0)) (Λ / μ)`, and `Ω` is positively
  invariant.
* Theorem 2. `field_dfe`, `dfe_mem_invariantRegion`, `eq_dfe_of_field_eq_zero`: `e⁽⁰⁾` is an
  equilibrium in `Ω` and the only equilibrium with `I = 0`. `reproductionNumber_eq_R0`:
  `R₀ = ρ(F V⁻¹)`. `hasFDerivAt_field_dfe`, `isHurwitz_dfeJacobian_iff`: the Jacobian at `e⁽⁰⁾`
  is Hurwitz iff `R₀ < 1`. `dfe_stable`, `dfe_locallyAsymptoticallyStable`: if `R₀ < 1`,
  forward solutions exist from every state near `e⁽⁰⁾`, which is locally exponentially and
  asymptotically stable. `dfe_unstable`, `not_isLyapunovStable_dfe`: if `R₀ > 1`, forward
  solutions from states with nonnegative entries arbitrarily close to `e⁽⁰⁾` leave a fixed
  ball around it, so `e⁽⁰⁾` is unstable. `reproductionNumber_eq_mul`:
  `R₀ = Λ β / (μ γ) · (1 - υ (1 - δ))`.
* Theorem 3. `eq_endemicState_of_field_eq_zero`, `field_endemicState`: the equilibria with
  `I > 0` are the states `endemicState P I` for the roots `I > 0` of `𝒜 I² + ℬ I + 𝒞 = 0`.
  `exists_endemic_iff`, `endemic_unique`, `endemicLevel_pos_and_root`: such an equilibrium
  exists iff `R₀ > 1`, and it is then `e⁽¹⁾ = endemicState P I⁽¹⁾` with `I⁽¹⁾ = endemicLevel P`.
  `endemicLevel_eq_quadratic_formula` (Eq. (14)) and `quadB_eq` (Eq. (9)) give the source's
  forms. `endemic_mem_invariantRegion`, `endemic_pos_iff`, `endemic_eq_zero_of_boundary`:
  `e⁽¹⁾` lies in `Ω`, and for `α > 0` all its entries are positive iff `υ < 1` and `δ > 0`.

Derived here: the existence and uniqueness of solutions, which the source presupposes; the
case `δ = 0` of Theorem 3, where `𝒜 = 0` and the quadratic is linear (the source treats
`𝒜 > 0`); and the reading of the source's "positive endemic equilibrium" as an equilibrium with
`I > 0`, whose entries `S, I₁` vanish for `υ = 1` and `I₂` vanishes for `δ = 0`
(`endemic_eq_zero_of_boundary`).

## References

* B. Yong, J. Hoseana and L. Owen, *Combating new COVID-19 variants in Indonesia: Is
  accelerating four-dose vaccinations sufficient?*, arXiv:2309.00219v1 (2023), Sections 2–4,
  Theorems 1–3; published in J. Interdiscip. Math. 28 (2025) 2491–2517.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002)
  29–48.
-/

@[expose] public section

open Matrix Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.Epidemiology.SISIReinfectionVaccination

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix MathlibExt.Analysis.ODE

/-! ### The model -/

/-- **Parameters of the SISI model.** Recruitment `Λ`, natural death rate `μ`, disease death
rate `μ'`, recovery rate `α`, transmission rate `β`, the factor `δ` by which the susceptibility
of `S₁` is reduced (the vaccine efficacy is `1 - δ`) and the vaccinated fraction `υ` of
recruits.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Table 2. -/
structure Params where
  /-- The recruitment rate `Λ`. -/
  Λ : ℝ
  /-- The natural death rate `μ`. -/
  μ : ℝ
  /-- The disease death rate `μ'`. -/
  μ' : ℝ
  /-- The recovery rate `α`. -/
  α : ℝ
  /-- The transmission rate `β`. -/
  β : ℝ
  /-- The susceptibility factor `δ` of `S₁`. -/
  δ : ℝ
  /-- The vaccinated fraction `υ` of recruits. -/
  υ : ℝ

namespace Params

/-- **Admissible parameters.** `μ > 0`, `0 ≤ δ ≤ 1`, `0 ≤ υ ≤ 1`, and `Λ, μ', α, β ≥ 0`. The
source takes `Λ, μ, μ', α, β > 0`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2. -/
structure Valid (P : Params) : Prop where
  /-- `Λ ≥ 0`. -/
  Λ_nonneg : 0 ≤ P.Λ
  /-- `μ > 0`. -/
  μ_pos : 0 < P.μ
  /-- `μ' ≥ 0`. -/
  μ'_nonneg : 0 ≤ P.μ'
  /-- `α ≥ 0`. -/
  α_nonneg : 0 ≤ P.α
  /-- `β ≥ 0`. -/
  β_nonneg : 0 ≤ P.β
  /-- `δ ≥ 0`. -/
  δ_nonneg : 0 ≤ P.δ
  /-- `δ ≤ 1`. -/
  δ_le_one : P.δ ≤ 1
  /-- `υ ≥ 0`. -/
  υ_nonneg : 0 ≤ P.υ
  /-- `υ ≤ 1`. -/
  υ_le_one : P.υ ≤ 1

/-- **Exit rate of an infected class.** `γ = μ + μ' + α`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Eq. (2). -/
def exitRate (P : Params) : ℝ :=
  P.μ + P.μ' + P.α

end Params

variable {P : Params}

private theorem exitRate_pos (hP : P.Valid) : 0 < P.exitRate := by
  have := hP.μ_pos; have := hP.μ'_nonneg; have := hP.α_nonneg
  unfold Params.exitRate; linarith

/-- **Total infected level.** For a state `(I₁, I₂ | S, S₁)` (entries `.inl 0`, `.inl 1`,
`.inr 0`, `.inr 1`), `I = I₁ + I₂`. -/
def infected (x : Fin 2 ⊕ Fin 2 → ℝ) : ℝ :=
  x (.inl 0) + x (.inl 1)

/-- **Total population.** For a state `x`, `N = I₁ + I₂ + S + S₁`, the sum of its entries.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Eq. (1). -/
def totalPopulation (x : Fin 2 ⊕ Fin 2 → ℝ) : ℝ :=
  ∑ i, x i

/-- **The vector field of the model.** On states `(I₁, I₂ | S, S₁)`, with `I = I₁ + I₂` and
`γ = μ + μ' + α`: `I₁' = β S I - γ I₁`, `I₂' = δ β S₁ I - γ I₂`,
`S' = (1 - υ) Λ - μ S - β S I` and `S₁' = υ Λ + α I - μ S₁ - δ β S₁ I`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Eq. (2). -/
noncomputable def field (P : Params) (x : Fin 2 ⊕ Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim
    ![P.β * x (.inr 0) * infected x - P.exitRate * x (.inl 0),
      P.δ * P.β * x (.inr 1) * infected x - P.exitRate * x (.inl 1)]
    ![(1 - P.υ) * P.Λ - P.μ * x (.inr 0) - P.β * x (.inr 0) * infected x,
      P.υ * P.Λ + P.α * infected x - P.μ * x (.inr 1) - P.δ * P.β * x (.inr 1) * infected x]

/-- **The region `Ω`.** The states with nonnegative entries and total population at most
`Λ / μ`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Theorem 1. -/
def invariantRegion (P : Params) : Set (Fin 2 ⊕ Fin 2 → ℝ) :=
  {x | 0 ≤ x ∧ totalPopulation x ≤ P.Λ / P.μ}

/-! ### Boundedness and the invariant region (Theorem 1) -/

/-- **Population balance.** For any parameters `P` and any state `x`, the entries of
`field P x` sum to `Λ - μ N - μ' I`, with `N = totalPopulation x` and `I = infected x`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, the equation for `dN/dt`
before Theorem 1. -/
theorem sum_field (P : Params) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    ∑ i, field P x i = P.Λ - P.μ * totalPopulation x - P.μ' * infected x := by
  simp only [field, totalPopulation, infected, Fintype.sum_sum_type, Fin.sum_univ_two,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Params.exitRate]
  ring

/-- **Equation for the infected level.** For any parameters `P` and any state `x`,
`I₁' + I₂' = (β (S + δ S₁) - γ) I` with `γ = μ + μ' + α`: the entries `.inl 0` and `.inl 1` of
`field P x` sum to `(β (x (.inr 0) + δ x (.inr 1)) - γ) * infected x`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Eq. (2). -/
theorem field_infected (P : Params) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    field P x (.inl 0) + field P x (.inl 1) =
      (P.β * (x (.inr 0) + P.δ * x (.inr 1)) - P.exitRate) * infected x := by
  simp only [field, infected, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem contDiff_field (P : Params) : ContDiff ℝ 1 (field P) := by
  have h0 : ContDiff ℝ 1 fun x : Fin 2 ⊕ Fin 2 → ℝ => x (.inl 0) := by fun_prop
  have h1 : ContDiff ℝ 1 fun x : Fin 2 ⊕ Fin 2 → ℝ => x (.inl 1) := by fun_prop
  have h2 : ContDiff ℝ 1 fun x : Fin 2 ⊕ Fin 2 → ℝ => x (.inr 0) := by fun_prop
  have h3 : ContDiff ℝ 1 fun x : Fin 2 ⊕ Fin 2 → ℝ => x (.inr 1) := by fun_prop
  have hI : ContDiff ℝ 1 fun x : Fin 2 ⊕ Fin 2 → ℝ => infected x := h0.add h1
  refine contDiff_pi.2 fun i => ?_
  rcases i with i | i <;> fin_cases i
  · exact ((contDiff_const.mul h2).mul hI).sub (contDiff_const.mul h0)
  · exact ((contDiff_const.mul h3).mul hI).sub (contDiff_const.mul h1)
  · exact (contDiff_const.sub (contDiff_const.mul h2)).sub ((contDiff_const.mul h2).mul hI)
  · exact ((contDiff_const.add (contDiff_const.mul hI)).sub (contDiff_const.mul h3)).sub
      ((contDiff_const.mul h3).mul hI)

private theorem field_inl_zero (P : Params) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    field P x (.inl 0) = P.β * x (.inr 0) * infected x - P.exitRate * x (.inl 0) := rfl

private theorem field_inl_one (P : Params) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    field P x (.inl 1) = P.δ * P.β * x (.inr 1) * infected x - P.exitRate * x (.inl 1) := rfl

private theorem field_inr_zero (P : Params) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    field P x (.inr 0) = (1 - P.υ) * P.Λ - P.μ * x (.inr 0) - P.β * x (.inr 0) * infected x :=
  rfl

private theorem field_inr_one (P : Params) (x : Fin 2 ⊕ Fin 2 → ℝ) :
    field P x (.inr 1) =
      P.υ * P.Λ + P.α * infected x - P.μ * x (.inr 1) - P.δ * P.β * x (.inr 1) * infected x :=
  rfl

private theorem forall_sum_fin_two {p : Fin 2 ⊕ Fin 2 → Prop} :
    (∀ i, p i) ↔ p (.inl 0) ∧ p (.inl 1) ∧ p (.inr 0) ∧ p (.inr 1) := by
  constructor
  · intro h; exact ⟨h _, h _, h _, h _⟩
  · rintro ⟨h0, h1, h2, h3⟩ (i | i) <;> fin_cases i
    exacts [h0, h1, h2, h3]

private theorem hasDerivAt_totalPopulation {x : ℝ → Fin 2 ⊕ Fin 2 → ℝ}
    {x' : Fin 2 ⊕ Fin 2 → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => totalPopulation (x s)) (∑ i, x' i) t := by
  unfold totalPopulation
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 hx i

private theorem field_nonneg_of_eq_zero (hP : P.Valid) {x : Fin 2 ⊕ Fin 2 → ℝ} (hx : 0 ≤ x) :
    ∀ i, x i = 0 → 0 ≤ field P x i := by
  have h0 : 0 ≤ x (.inl 0) := hx _
  have h1 : 0 ≤ x (.inl 1) := hx _
  have h2 : 0 ≤ x (.inr 0) := hx _
  have h3 : 0 ≤ x (.inr 1) := hx _
  have hI : 0 ≤ infected x := add_nonneg h0 h1
  have := hP.β_nonneg; have := hP.δ_nonneg; have := hP.α_nonneg; have := hP.Λ_nonneg
  have := hP.υ_nonneg; have := hP.υ_le_one
  refine forall_sum_fin_two.2 ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
  · rw [field_inl_zero, hi]
    have : 0 ≤ P.β * x (.inr 0) * infected x := by positivity
    linarith
  · rw [field_inl_one, hi]
    have : 0 ≤ P.δ * P.β * x (.inr 1) * infected x := by positivity
    linarith
  · rw [field_inr_zero, hi]
    have : 0 ≤ (1 - P.υ) * P.Λ := mul_nonneg (by linarith) hP.Λ_nonneg
    linarith
  · rw [field_inr_one, hi]
    have : 0 ≤ P.υ * P.Λ + P.α * infected x := by positivity
    linarith

/-- **Nonnegative global solutions.** For admissible parameters `P` and a state `x₀` with
nonnegative entries, there is a forward solution `x` of `x' = field P x` with `x 0 = x₀` whose
entries are nonnegative at every `t ≥ 0`. It is `M` times a forward solution of the rescaled
field in the solid simplex, with `M = max (N(x₀)) (Λ / μ) + 1`. -/
private theorem exists_isForwardSolution_nonneg (hP : P.Valid) {x₀ : Fin 2 ⊕ Fin 2 → ℝ}
    (h₀ : 0 ≤ x₀) :
    ∃ x : ℝ → Fin 2 ⊕ Fin 2 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field P) x ∧
      ∀ t, 0 ≤ t → 0 ≤ x t := by
  have hμ := hP.μ_pos
  set M := max (totalPopulation x₀) (P.Λ / P.μ) + 1 with hMdef
  have hmax := le_max_right (totalPopulation x₀) (P.Λ / P.μ)
  have hM : 0 < M := by
    have := div_nonneg hP.Λ_nonneg hμ.le
    linarith
  have hΛM : P.Λ < P.μ * M := by
    have h2 : P.Λ / P.μ < M := by linarith
    rwa [div_lt_iff₀ hμ, mul_comm] at h2
  set g : (Fin 2 ⊕ Fin 2 → ℝ) → Fin 2 ⊕ Fin 2 → ℝ := fun y => M⁻¹ • field P (M • y) with hg
  have hgC : ContDiff ℝ 1 g := ((contDiff_field P).comp (contDiff_const_smul M)).const_smul M⁻¹
  have hbd : ∀ y ∈ solidSimplex (Fin 2 ⊕ Fin 2), (∀ i, y i = 0 → 0 ≤ g y i) ∧
      (∑ i, y i = 1 → ∑ i, g y i ≤ 0) := by
    intro y hy
    have hxy : 0 ≤ M • y := fun i => by simpa using mul_nonneg hM.le (hy.1 i)
    refine ⟨fun i hi => ?_, fun hs => ?_⟩
    · have := field_nonneg_of_eq_zero hP hxy i (by simp [hi])
      simp only [hg, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hM.le) this
    · have hsum : ∑ i, g y i = M⁻¹ * ∑ i, field P (M • y) i := by
        simp only [hg, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have hN : totalPopulation (M • y) = M := by
        simp only [totalPopulation, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs, mul_one]
      have hI : 0 ≤ infected (M • y) := add_nonneg (hxy _) (hxy _)
      rw [hsum, sum_field, hN]
      have : P.Λ - P.μ * M - P.μ' * infected (M • y) ≤ 0 := by
        nlinarith [mul_nonneg hP.μ'_nonneg hI]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hM.le) this
  have hy₀ : M⁻¹ • x₀ ∈ solidSimplex (Fin 2 ⊕ Fin 2) := by
    refine ⟨fun i => ?_, ?_⟩
    · simpa using mul_nonneg (inv_nonneg.2 hM.le) (h₀ i)
    · have : ∑ i, (M⁻¹ • x₀) i = M⁻¹ * totalPopulation x₀ := by
        simp only [totalPopulation, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [this, inv_mul_le_iff₀ hM]
      linarith [le_max_left (totalPopulation x₀) (P.Λ / P.μ)]
  obtain ⟨y, hy0, hy⟩ := exists_forward_solution_solidSimplex hgC.locallyLipschitz hbd 0 hy₀
  have hMM : M * M⁻¹ = 1 := mul_inv_cancel₀ hM.ne'
  refine ⟨fun t => M • y t, ?_, fun t ht => ?_, fun t ht i => ?_⟩
  · simp only [hy0, smul_smul, hMM, one_smul]
  · have h := (hy t ht).2.const_smul M
    convert h using 1
    simp only [hg, smul_smul, hMM, one_smul]
  · simpa using mul_nonneg hM.le ((hy t ht).1.1 i)

/-- **Global existence.** For admissible parameters `P`, every state `x₀` with nonnegative
entries is the initial state of a forward solution of `x' = field P x`: a function `x` with
`x 0 = x₀` and derivative `field P (x t)` at every `t ≥ 0`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Theorem 1 (which
presupposes the solution); derived here from forward existence in the solid simplex
(`exists_forward_solution_solidSimplex`) for the rescaled field, which points into it. -/
theorem exists_isForwardSolution (hP : P.Valid) {x₀ : Fin 2 ⊕ Fin 2 → ℝ} (h₀ : 0 ≤ x₀) :
    ∃ x : ℝ → Fin 2 ⊕ Fin 2 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field P) x := by
  obtain ⟨x, hx0, hx, -⟩ := exists_isForwardSolution_nonneg hP h₀
  exact ⟨x, hx0, hx⟩

/-- **Uniqueness.** For any parameters `P`, two forward solutions `x`, `y` of
`x' = field P x` with `x 0 = y 0` agree at every time `t ≥ 0`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Theorem 1 (which speaks of
the solution); derived here from Grönwall's inequality
(`ODE_solution_unique_of_mem_Icc_right`), the field being polynomial. -/
theorem isForwardSolution_unique (P : Params) {x y : ℝ → Fin 2 ⊕ Fin 2 → ℝ}
    (hx : IsForwardSolution (field P) x) (hy : IsForwardSolution (field P) y)
    (h0 : x 0 = y 0) {t : ℝ} (ht : 0 ≤ t) : x t = y t := by
  have hcx : ContinuousOn x (Set.Icc 0 t) :=
    fun s hs => (hx s hs.1).continuousAt.continuousWithinAt
  have hcy : ContinuousOn y (Set.Icc 0 t) :=
    fun s hs => (hy s hs.1).continuousAt.continuousWithinAt
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hcx
  obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn hcy
  obtain ⟨K, hK⟩ := (contDiff_field P).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Fin 2 ⊕ Fin 2 → ℝ) (max Cx Cy)) (isCompact_closedBall _ _)
  have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => field P)
    (s := fun _ => Metric.closedBall 0 (max Cx Cy)) (fun _ _ => hK) hcx
    (fun s hs => (hx s hs.1).hasDerivWithinAt)
    (fun s hs => mem_closedBall_zero_iff.2 ((hCx s (Set.Ico_subset_Icc_self hs)).trans
      (le_max_left _ _))) hcy
    (fun s hs => (hy s hs.1).hasDerivWithinAt)
    (fun s hs => mem_closedBall_zero_iff.2 ((hCy s (Set.Ico_subset_Icc_self hs)).trans
      (le_max_right _ _))) h0
  exact this ⟨ht, le_rfl⟩

/-- **Positivity.** For admissible parameters `P`, a forward solution `x` of `x' = field P x`
whose initial state `x 0` has nonnegative entries has nonnegative entries at every time
`t ≥ 0`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, the positivity argument
before Theorem 1. -/
theorem nonneg_of_isForwardSolution (hP : P.Valid) {x : ℝ → Fin 2 ⊕ Fin 2 → ℝ}
    (hx : IsForwardSolution (field P) x) (h0 : 0 ≤ x 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ x t := by
  obtain ⟨y, hy0, hy, hynn⟩ := exists_isForwardSolution_nonneg hP h0
  rw [isForwardSolution_unique P hx hy hy0.symm ht]
  exact hynn t ht

/-- **Population bound.** For admissible parameters `P` and a forward solution `x` of
`x' = field P x` whose initial state has nonnegative entries,
`N(t) ≤ Λ/μ + (N(0) - Λ/μ) e^{-μ t}` at every time `t ≥ 0`, with `N = totalPopulation`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, the bound on `N(t)`
before Theorem 1. -/
theorem totalPopulation_le (hP : P.Valid) {x : ℝ → Fin 2 ⊕ Fin 2 → ℝ}
    (hx : IsForwardSolution (field P) x) (h0 : 0 ≤ x 0) {t : ℝ} (ht : 0 ≤ t) :
    totalPopulation (x t) ≤
      P.Λ / P.μ + (totalPopulation (x 0) - P.Λ / P.μ) * Real.exp (-(P.μ * t)) := by
  have hμ := hP.μ_pos
  set g : ℝ → ℝ := fun s => (totalPopulation (x s) - P.Λ / P.μ) * Real.exp (P.μ * s) with hg
  have hgd : ∀ s, 0 ≤ s → HasDerivAt g (-(Real.exp (P.μ * s) * (P.μ' * infected (x s)))) s := by
    intro s hs
    have h1 := ((hasDerivAt_totalPopulation (hx s hs)).sub_const (P.Λ / P.μ)).mul
      ((hasDerivAt_id s).const_mul P.μ).exp
    convert h1 using 1
    · funext r
      simp [hg]
    rw [sum_field]
    simp only [id]
    field_simp
    ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s hs => (hgd s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hgd s (le_of_lt hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hgd s (le_of_lt hs)).deriv]
      have hnn := nonneg_of_isForwardSolution hP hx h0 (le_of_lt hs)
      have : 0 ≤ P.μ' * infected (x s) :=
        mul_nonneg hP.μ'_nonneg (add_nonneg (hnn _) (hnn _))
      have := Real.exp_pos (P.μ * s)
      nlinarith
  have hle : g t ≤ g 0 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [hg, mul_zero, Real.exp_zero, mul_one] at hle
  have he : Real.exp (P.μ * t) * Real.exp (-(P.μ * t)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(P.μ * t))
  have h2 := mul_le_mul_of_nonneg_right hle hpos.le
  rw [mul_assoc, he, mul_one] at h2
  linarith

/-- **Boundedness.** For admissible parameters `P` and a forward solution `x` of
`x' = field P x` whose initial state has nonnegative entries, `‖x t‖ ≤ max (N(0)) (Λ / μ)`
(sup norm) at every time `t ≥ 0`, with `N = totalPopulation`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Theorem 1. -/
theorem norm_le_of_isForwardSolution (hP : P.Valid) {x : ℝ → Fin 2 ⊕ Fin 2 → ℝ}
    (hx : IsForwardSolution (field P) x) (h0 : 0 ≤ x 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ max (totalPopulation (x 0)) (P.Λ / P.μ) := by
  have hnn := nonneg_of_isForwardSolution hP hx h0 ht
  have hN := totalPopulation_le hP hx h0 ht
  have he := Real.exp_pos (-(P.μ * t))
  have he1 : Real.exp (-(P.μ * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hP.μ_pos])
  have hNle : totalPopulation (x t) ≤ max (totalPopulation (x 0)) (P.Λ / P.μ) := by
    rcases le_total (totalPopulation (x 0)) (P.Λ / P.μ) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hM : 0 ≤ max (totalPopulation (x 0)) (P.Λ / P.μ) :=
    le_max_of_le_right (div_nonneg hP.Λ_nonneg hP.μ_pos.le)
  refine (pi_norm_le_iff_of_nonneg hM).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn i)]
  exact (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)).trans hNle

/-- **Positive invariance of `Ω`.** For admissible parameters `P`, a forward solution `x` of
`x' = field P x` with `x 0 ∈ Ω` (nonnegative entries and `N ≤ Λ / μ`) satisfies `x t ∈ Ω` at
every time `t ≥ 0`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Theorem 1. -/
theorem mem_invariantRegion (hP : P.Valid) {x : ℝ → Fin 2 ⊕ Fin 2 → ℝ}
    (hx : IsForwardSolution (field P) x) (h0 : x 0 ∈ invariantRegion P) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ invariantRegion P := by
  refine ⟨nonneg_of_isForwardSolution hP hx h0.1 ht, ?_⟩
  have hN := totalPopulation_le hP hx h0.1 ht
  have he := Real.exp_pos (-(P.μ * t))
  have h1 : totalPopulation (x 0) - P.Λ / P.μ ≤ 0 := by linarith [h0.2]
  nlinarith

/-! ### The disease-free equilibrium and the threshold `R₀` (Theorem 2) -/

/-- **The disease-free equilibrium.** `I₁ = I₂ = 0`, `S = (1 - υ) Λ / μ` and `S₁ = υ Λ / μ`,
the source's `e⁽⁰⁾ = ((1 - υ) Λ / μ, 0, υ Λ / μ, 0)` in the order `(S, I₁, S₁, I₂)`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, Eq. (5). -/
noncomputable def dfe (P : Params) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim 0 ![(1 - P.υ) * P.Λ / P.μ, P.υ * P.Λ / P.μ]

/-- **The basic reproduction number.** `R₀ = Λ β (δ υ + 1 - υ) / (μ (μ + μ' + α))`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, Eq. (6). -/
noncomputable def reproductionNumber (P : Params) : ℝ :=
  P.Λ * P.β * (P.δ * P.υ + 1 - P.υ) / (P.μ * P.exitRate)

/-- **New infections at the disease-free state.** The matrix `F` with rows `I₁`, `I₂` and
columns `I₁`, `I₂`: both entries of the `I₁` row are `β S⁰` and both entries of the `I₂` row are
`δ β S₁⁰`, with `S⁰ = (1 - υ) Λ / μ` and `S₁⁰ = υ Λ / μ`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1: the new-infection terms
of the `I₁` and `I₂` rows of the Jacobian `J(e⁽⁰⁾)`, in its `I₁` and `I₂` columns (the
next-generation split is derived). -/
noncomputable def newInfections (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.β * ((1 - P.υ) * P.Λ / P.μ), P.β * ((1 - P.υ) * P.Λ / P.μ);
    P.δ * P.β * (P.υ * P.Λ / P.μ), P.δ * P.β * (P.υ * P.Λ / P.μ)]

/-- **Transitions out of the infected classes.** `V = γ • 1` with `γ = μ + μ' + α`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1: the remaining terms of
the `I₁` and `I₂` rows of `J(e⁽⁰⁾)` in its `I₁` and `I₂` columns (the next-generation split is
derived). -/
noncomputable def transitions (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  P.exitRate • 1

/-- **Coupling block of the Jacobian.** Rows `S`, `S₁` and columns `I₁`, `I₂`: both entries of
the `S` row are `-β S⁰` and both entries of the `S₁` row are `α - δ β S₁⁰`, with
`S⁰ = (1 - υ) Λ / μ` and `S₁⁰ = υ Λ / μ`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, `J(e⁽⁰⁾)`. -/
noncomputable def couplingBlock (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(P.β * ((1 - P.υ) * P.Λ / P.μ)), -(P.β * ((1 - P.υ) * P.Λ / P.μ));
    P.α - P.δ * P.β * (P.υ * P.Λ / P.μ), P.α - P.δ * P.β * (P.υ * P.Λ / P.μ)]

/-- **Uninfected block of the Jacobian.** `D = (-μ) • 1` on the classes `S`, `S₁`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, `J(e⁽⁰⁾)`. -/
noncomputable def uninfectedBlock (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-P.μ) • 1

/-- **The Jacobian at the disease-free state.** `[[F - V, 0], [C, D]]` in the block order
`(I₁, I₂ | S, S₁)`, with `F = newInfections P`, `V = transitions P`, `C = couplingBlock P` and
`D = uninfectedBlock P`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, `J(e⁽⁰⁾)` (rows and
columns reordered). -/
noncomputable def dfeJacobian (P : Params) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (newInfections P - transitions P) 0 (couplingBlock P) (uninfectedBlock P)

/-- **The disease-free state is an equilibrium.** For admissible parameters `P`,
`field P (dfe P) = 0`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, Eq. (5). -/
theorem field_dfe (hP : P.Valid) : field P (dfe P) = 0 := by
  have hμ := hP.μ_pos.ne'
  funext i
  revert i
  refine forall_sum_fin_two.2 ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [field_inl_zero, field_inl_one, field_inr_zero, field_inr_one, infected, dfe,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp <;> ring

/-- **The disease-free state lies in `Ω`.** For admissible parameters `P`, `dfe P` lies in
`Ω` (nonnegative entries and `N ≤ Λ / μ`) and has total population exactly `Λ / μ`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, Eq. (5), and Theorem 1. -/
theorem dfe_mem_invariantRegion (hP : P.Valid) :
    dfe P ∈ invariantRegion P ∧ totalPopulation (dfe P) = P.Λ / P.μ := by
  have hμ := hP.μ_pos
  have h1 : 0 ≤ (1 - P.υ) * P.Λ / P.μ :=
    div_nonneg (mul_nonneg (by linarith [hP.υ_le_one]) hP.Λ_nonneg) hμ.le
  have h2 : 0 ≤ P.υ * P.Λ / P.μ := div_nonneg (mul_nonneg hP.υ_nonneg hP.Λ_nonneg) hμ.le
  have hN : totalPopulation (dfe P) = P.Λ / P.μ := by
    simp only [totalPopulation, dfe, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  refine ⟨⟨fun i => ?_, hN.le⟩, hN⟩
  revert i
  refine forall_sum_fin_two.2 ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [dfe, h1, h2]

/-- **Uniqueness of the disease-free equilibrium.** For admissible parameters `P`, an
equilibrium `x` (`field P x = 0`) with total infected level `I₁ + I₂ = 0` is `dfe P`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, Theorem 2. -/
theorem eq_dfe_of_field_eq_zero (hP : P.Valid) {x : Fin 2 ⊕ Fin 2 → ℝ} (hx : field P x = 0)
    (hI : infected x = 0) : x = dfe P := by
  have hμ := hP.μ_pos
  have hγ := exitRate_pos hP
  have h0 := congrFun hx (.inl 0)
  have h1 := congrFun hx (.inl 1)
  have h2 := congrFun hx (.inr 0)
  have h3 := congrFun hx (.inr 1)
  rw [field_inl_zero, hI, Pi.zero_apply] at h0
  rw [field_inl_one, hI, Pi.zero_apply] at h1
  rw [field_inr_zero, hI, Pi.zero_apply] at h2
  rw [field_inr_one, hI, Pi.zero_apply] at h3
  funext i
  revert i
  refine forall_sum_fin_two.2 ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [dfe, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · nlinarith
  · nlinarith
  · rw [eq_div_iff hμ.ne']; linarith
  · rw [eq_div_iff hμ.ne']; linarith

private theorem reproductionNumber_nonneg (hP : P.Valid) : 0 ≤ reproductionNumber P := by
  have := hP.υ_le_one
  have : 0 ≤ P.δ * P.υ := mul_nonneg hP.δ_nonneg hP.υ_nonneg
  have : 0 ≤ P.δ * P.υ + 1 - P.υ := by linarith
  have := exitRate_pos hP
  have := hP.μ_pos
  unfold reproductionNumber
  have := hP.Λ_nonneg; have := hP.β_nonneg
  positivity

private theorem newInfections_nonneg (hP : P.Valid) (i j : Fin 2) : 0 ≤ newInfections P i j := by
  have hμ := hP.μ_pos
  have h1 : 0 ≤ (1 - P.υ) * P.Λ / P.μ :=
    div_nonneg (mul_nonneg (by linarith [hP.υ_le_one]) hP.Λ_nonneg) hμ.le
  have h2 : 0 ≤ P.υ * P.Λ / P.μ := div_nonneg (mul_nonneg hP.υ_nonneg hP.Λ_nonneg) hμ.le
  have := hP.β_nonneg; have := hP.δ_nonneg
  fin_cases i <;> fin_cases j
  · change 0 ≤ P.β * ((1 - P.υ) * P.Λ / P.μ); positivity
  · change 0 ≤ P.β * ((1 - P.υ) * P.Λ / P.μ); positivity
  · change 0 ≤ P.δ * P.β * (P.υ * P.Λ / P.μ); positivity
  · change 0 ≤ P.δ * P.β * (P.υ * P.Λ / P.μ); positivity

private theorem transitions_isNonsingularMMatrix (hP : P.Valid) :
    (transitions P).IsNonsingularMMatrix :=
  isNonsingularMMatrix_smul_one (exitRate_pos hP)

private theorem isHurwitz_uninfectedBlock (hP : P.Valid) : (uninfectedBlock P).IsHurwitz :=
  isHurwitz_smul_one (neg_neg_of_pos hP.μ_pos)

private theorem mem_spectrum_vecMulVec (a b : Fin 2 → ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (vecMulVec a b) ↔ z = b ⬝ᵥ a := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_vecMulVec, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X,
    smul_eq_mul, Fintype.card_fin, dotProduct_comm a b]
  constructor
  · intro h
    have : z * (z - b ⬝ᵥ a) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hz)
  · intro h
    rw [h]
    ring

private theorem spectralRadius_vecMulVec (a b : Fin 2 → ℂ) :
    spectralRadius ℂ (vecMulVec a b) = (‖b ⬝ᵥ a‖₊ : ℝ≥0∞) := by
  rw [spectralRadius_eq_of_unital]
  simp only [eNorm_eq_nnNorm]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    by_cases h0 : z = 0
    · simp [h0]
    · rw [(mem_spectrum_vecMulVec a b h0).1 hz]
  · by_cases h0 : b ⬝ᵥ a = 0
    · simp [h0]
    · exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (vecMulVec a b)) => (‖k‖₊ : ℝ≥0∞))
        (b ⬝ᵥ a) ((mem_spectrum_vecMulVec a b h0).2 rfl)

/-- **`R₀` is the spectral radius of `F V⁻¹`.** For admissible parameters `P`,
`reproductionNumber P = R0 (newInfections P) (transitions P)`, the spectral radius of `F V⁻¹`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, after Eq. (6) (the
next-generation approach); derived here. -/
theorem reproductionNumber_eq_R0 (hP : P.Valid) :
    reproductionNumber P = R0 (newInfections P) (transitions P) := by
  have hγ := (exitRate_pos hP).ne'
  have hμ := hP.μ_pos.ne'
  have hinv : (transitions P)⁻¹ = P.exitRate⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [transitions, smul_mul_smul, mul_one, inv_mul_cancel₀ hγ, one_smul]
  have hmap : (newInfections P * (transitions P)⁻¹).map (algebraMap ℝ ℂ) =
      vecMulVec (fun i => ((![P.β * ((1 - P.υ) * P.Λ / P.μ), P.δ * P.β * (P.υ * P.Λ / P.μ)] i /
        P.exitRate : ℝ) : ℂ)) (fun _ => (1 : ℂ)) := by
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [newInfections, vecMulVec_apply, div_eq_mul_inv] <;> ring
  rw [R0, hmap, spectralRadius_vecMulVec, ENNReal.coe_toReal, coe_nnNorm]
  have hdot : (fun _ => (1 : ℂ)) ⬝ᵥ (fun i => ((![P.β * ((1 - P.υ) * P.Λ / P.μ),
      P.δ * P.β * (P.υ * P.Λ / P.μ)] i / P.exitRate : ℝ) : ℂ)) =
      ((reproductionNumber P : ℝ) : ℂ) := by
    simp only [dotProduct, Fin.sum_univ_two, one_mul]
    rw [← Complex.ofReal_add]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, reproductionNumber]
    field_simp
    ring
  rw [hdot, Complex.norm_real, Real.norm_of_nonneg (reproductionNumber_nonneg hP)]

/-- **Derivative of the field at the disease-free state.** For any parameters `P`, the field
has Fréchet derivative `dfeJacobian P` at `dfe P`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, the Jacobians `J` and
`J(e⁽⁰⁾)` (rows and columns reordered). -/
theorem hasFDerivAt_field_dfe (P : Params) :
    HasFDerivAt (field P) (LinearMap.toContinuousLinearMap (Matrix.toLin' (dfeJacobian P)))
      (dfe P) := by
  have hp : ∀ k : Fin 2 ⊕ Fin 2, HasFDerivAt (fun z : Fin 2 ⊕ Fin 2 → ℝ => z k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 => ℝ) k) (dfe P) :=
    fun k => hasFDerivAt_apply k (dfe P)
  have hI := (hp (.inl 0)).add (hp (.inl 1))
  have hd0 : dfe P (.inl 0) = 0 := rfl
  have hd1 : dfe P (.inl 1) = 0 := rfl
  have hdS : dfe P (.inr 0) = (1 - P.υ) * P.Λ / P.μ := rfl
  have hdS₁ : dfe P (.inr 1) = P.υ * P.Λ / P.μ := rfl
  rw [hasFDerivAt_pi']
  rintro (i | j)
  · fin_cases i
    · have h := (((hp (.inr 0)).const_mul P.β).mul hI).sub ((hp (.inl 0)).const_mul P.exitRate)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, newInfections, transitions, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hd0, hd1, hdS]
        ring
      · simp [field, infected]
    · have h := ((((hp (.inr 1)).const_mul P.β).const_mul P.δ).mul hI).sub
        ((hp (.inl 1)).const_mul P.exitRate)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, newInfections, transitions, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hd0, hd1, hdS₁]
        ring
      · simp only [field, infected, Sum.elim_inl, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
  · fin_cases j
    · have h := ((hasFDerivAt_const ((1 - P.υ) * P.Λ) (dfe P)).sub
        ((hp (.inr 0)).const_mul P.μ)).sub (((hp (.inr 0)).const_mul P.β).mul hI)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, couplingBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hd0, hd1, hdS]
        ring
      · simp [field, infected]
    · have h := (((hasFDerivAt_const (P.υ * P.Λ) (dfe P)).add (hI.const_mul P.α)).sub
        ((hp (.inr 1)).const_mul P.μ)).sub ((((hp (.inr 1)).const_mul P.β).const_mul P.δ).mul hI)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · ext v
        simp [dfeJacobian, couplingBlock, uninfectedBlock, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hd0, hd1, hdS₁]
        ring
      · simp only [field, infected, Sum.elim_inr, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring

/-- **Linear threshold.** For admissible parameters `P`, every eigenvalue of the Jacobian
`dfeJacobian P` at the disease-free state has negative real part iff `R₀ < 1`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, the eigenvalues of
`J(e⁽⁰⁾)` before Theorem 2. -/
theorem isHurwitz_dfeJacobian_iff (hP : P.Valid) :
    (dfeJacobian P).IsHurwitz ↔ reproductionNumber P < 1 := by
  rw [dfeJacobian, isHurwitz_fromBlocks_zero₁₂_iff,
    isHurwitz_sub_iff_R0_lt_one (newInfections_nonneg hP) (transitions_isNonsingularMMatrix hP),
    ← reproductionNumber_eq_R0 hP]
  exact and_iff_left (isHurwitz_uninfectedBlock hP)

/-- **Local exponential stability below the threshold.** For admissible parameters `P` with
`R₀ < 1`, there is `r > 0` such that every state `x₀` with `‖x₀ - e⁽⁰⁾‖ < r` is the initial
state of a forward solution of `x' = field P x`, and the disease-free state `e⁽⁰⁾ = dfe P` is
locally exponentially stable: there are `r', C, a > 0` such that every forward solution with
`‖x(0) - e⁽⁰⁾‖ < r'` satisfies `‖x(t) - e⁽⁰⁾‖ ≤ C e^{-a t} ‖x(0) - e⁽⁰⁾‖` for all `t ≥ 0`
(sup norm).

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, Theorem 2. -/
theorem dfe_stable (hP : P.Valid) (h : reproductionNumber P < 1) :
    (∃ r > 0, ∀ x₀ : Fin 2 ⊕ Fin 2 → ℝ, ‖x₀ - dfe P‖ < r →
      ∃ x : ℝ → Fin 2 ⊕ Fin 2 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field P) x) ∧
      IsLocallyExponentiallyStable (field P) (dfe P) := by
  obtain ⟨r, K, a, hr, hK, ha, H⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt
      (field_dfe hP) (hasFDerivAt_field_dfe P) ((isHurwitz_dfeJacobian_iff hP).2 h)
      (contDiff_field P).contDiffAt
  exact ⟨⟨r, hr, fun x₀ hx₀ => (H x₀ hx₀).1⟩,
    r, K, a, hr, hK, ha, fun x hx hx0 t ht => (H (x 0) hx0).2 x hx rfl t ht⟩

/-- **Local asymptotic stability below the threshold.** For admissible parameters `P` with
`R₀ < 1`, the disease-free state `e⁽⁰⁾ = dfe P` is Lyapunov stable for `x' = field P x`, and
there is `r > 0` such that every forward solution with `‖x(0) - e⁽⁰⁾‖ < r` converges to `e⁽⁰⁾`
as `t → ∞`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, Theorem 2. -/
theorem dfe_locallyAsymptoticallyStable (hP : P.Valid) (h : reproductionNumber P < 1) :
    IsLyapunovStable (field P) (dfe P) ∧ ∃ r > 0, ∀ x : ℝ → Fin 2 ⊕ Fin 2 → ℝ,
      IsForwardSolution (field P) x → ‖x 0 - dfe P‖ < r → Tendsto x atTop (𝓝 (dfe P)) := by
  have hs := (dfe_stable hP h).2
  refine ⟨hs.isLyapunovStable, ?_⟩
  obtain ⟨r, K, a, hr, hK, ha, H⟩ := hs
  refine ⟨r, hr, fun x hx hx0 => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun t : ℝ => Real.exp (-(a * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  have h2 := (h1.const_mul K).mul_const ‖x 0 - dfe P‖
  rw [mul_zero, zero_mul] at h2
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h2
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact H x hx hx0 t ht

/-- **Instability above the threshold.** For admissible parameters `P` with `R₀ > 1`, there
is `ε > 0` such that for every `r > 0` some forward solution `x` of `x' = field P x` starts at a
state with nonnegative entries and `‖x(0) - e⁽⁰⁾‖ < r`, and reaches `‖x(t) - e⁽⁰⁾‖ ≥ ε` at some
time `t ≥ 0`, with `e⁽⁰⁾ = dfe P`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, Theorem 2. -/
theorem dfe_unstable (hP : P.Valid) (h : 1 < reproductionNumber P) :
    ∃ ε > 0, ∀ r > 0, ∃ x : ℝ → Fin 2 ⊕ Fin 2 → ℝ, IsForwardSolution (field P) x ∧
      0 ≤ x 0 ∧ ‖x 0 - dfe P‖ < r ∧ ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - dfe P‖ := by
  have hμ := hP.μ_pos
  have hγ := exitRate_pos hP
  have hβ := hP.β_nonneg
  have hδ := hP.δ_nonneg
  set S0 := (1 - P.υ) * P.Λ / P.μ with hS0
  set S1 := P.υ * P.Λ / P.μ with hS1
  set lam := P.β * (S0 + P.δ * S1) - P.exitRate with hlam
  have hlam_eq : lam = P.exitRate * (reproductionNumber P - 1) := by
    simp only [hlam, hS0, hS1, reproductionNumber]
    field_simp
    ring
  have hlam_pos : 0 < lam := by rw [hlam_eq]; exact mul_pos hγ (by linarith)
  set B := P.β * (1 + P.δ) + 1 with hB
  have hBpos : 0 < B := by positivity
  refine ⟨lam / (2 * B), by positivity, fun r hr => ?_⟩
  set ε := lam / (2 * B) with hε
  have hεpos : 0 < ε := by positivity
  set η := min r ε / 2 with hη
  have hηpos : 0 < η := by positivity
  have hηr : η < r := by have := min_le_left r ε; linarith
  have hηε : η < ε := by have := min_le_right r ε; linarith
  have hS0nn : 0 ≤ S0 := div_nonneg (mul_nonneg (by linarith [hP.υ_le_one]) hP.Λ_nonneg) hμ.le
  have hS1nn : 0 ≤ S1 := div_nonneg (mul_nonneg hP.υ_nonneg hP.Λ_nonneg) hμ.le
  set x₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![η, 0] ![S0, S1] with hx₀
  have hx₀nn : 0 ≤ x₀ := by
    intro i
    revert i
    refine forall_sum_fin_two.2 ⟨?_, ?_, ?_, ?_⟩ <;> simp [hx₀, hηpos.le, hS0nn, hS1nn]
  have hdist : ‖x₀ - dfe P‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg hηpos.le).2 fun i => ?_
    revert i
    refine forall_sum_fin_two.2 ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [hx₀, dfe, hS0, hS1, abs_of_pos hηpos, hηpos.le]
  obtain ⟨x, hx0, hx⟩ := exists_isForwardSolution hP hx₀nn
  refine ⟨x, hx, hx0 ▸ hx₀nn, hx0 ▸ hdist.trans_lt hηr, ?_⟩
  by_contra hstay
  push Not at hstay
  have hcoord : ∀ t, 0 ≤ t → ∀ i, |x t i - dfe P i| < ε := fun t ht i => by
    have := norm_le_pi_norm (x t - dfe P) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    exact this.trans_lt (hstay t ht)
  set u : ℝ → ℝ := fun t => infected (x t) with hu
  have hud : ∀ t, 0 ≤ t → HasDerivAt u
      ((P.β * (x t (.inr 0) + P.δ * x t (.inr 1)) - P.exitRate) * u t) t := by
    intro t ht
    have h01 := (hasDerivAt_pi.1 (hx t ht) (.inl 0)).add (hasDerivAt_pi.1 (hx t ht) (.inl 1))
    rw [field_infected] at h01
    exact h01
  have hgrow : ∀ t, 0 ≤ t → 0 < u t →
      lam / 2 * u t ≤ (P.β * (x t (.inr 0) + P.δ * x t (.inr 1)) - P.exitRate) * u t := by
    intro t ht hut
    have h2 := hcoord t ht (.inr 0)
    have h3 := hcoord t ht (.inr 1)
    have hd2 : dfe P (.inr 0) = S0 := rfl
    have hd3 : dfe P (.inr 1) = S1 := rfl
    rw [hd2, abs_lt] at h2
    rw [hd3, abs_lt] at h3
    have hBε : B * ε = lam / 2 := by rw [hε]; field_simp
    have key : lam / 2 ≤ P.β * (x t (.inr 0) + P.δ * x t (.inr 1)) - P.exitRate := by
      nlinarith [mul_nonneg hβ (by linarith : 0 ≤ x t (.inr 0) - S0 + ε),
        mul_nonneg (mul_nonneg hβ hδ) (by linarith : 0 ≤ x t (.inr 1) - S1 + ε)]
    exact mul_le_mul_of_nonneg_right key hut.le
  have hu0 : u 0 = η := by simp [hu, hx0, hx₀, infected]
  set T := 2 * ε / (η * (lam / 2)) with hT
  have hT0 : 0 ≤ T := by positivity
  have h1 := mul_exp_le_of_hasDerivAt hud (by rw [hu0]; exact hηpos) hgrow hT0
  have h2 : u T < 2 * ε := by
    have a := hcoord T hT0 (.inl 0)
    have b := hcoord T hT0 (.inl 1)
    have hd0 : dfe P (.inl 0) = 0 := rfl
    have hd1 : dfe P (.inl 1) = 0 := rfl
    rw [hd0, sub_zero] at a
    rw [hd1, sub_zero] at b
    simp only [hu, infected]
    linarith [le_abs_self (x T (.inl 0)), le_abs_self (x T (.inl 1))]
  have h3 : lam / 2 * T + 1 ≤ Real.exp (lam / 2 * T) := Real.add_one_le_exp _
  have h4 : η * (lam / 2 * T) = 2 * ε := by rw [hT]; field_simp
  rw [hu0] at h1
  nlinarith [mul_le_mul_of_nonneg_left h3 hηpos.le]

/-- **The disease-free state is unstable above the threshold.** For admissible parameters `P`
with `R₀ > 1`, the disease-free state `dfe P` is not Lyapunov stable for `x' = field P x`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, Theorem 2. -/
theorem not_isLyapunovStable_dfe (hP : P.Valid) (h : 1 < reproductionNumber P) :
    ¬ IsLyapunovStable (field P) (dfe P) := by
  obtain ⟨ε, hε, H⟩ := dfe_unstable hP h
  exact not_isLyapunovStable_of_escape hε fun r hr => by
    obtain ⟨x, hx, -, h0, ht⟩ := H r hr
    exact ⟨x, hx, h0, ht⟩

/-! ### The endemic equilibrium (Theorem 3) -/

/-- **Leading coefficient of the endemic quadratic.** `𝒜 = δ β² (μ + μ')`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Eq. (8). -/
noncomputable def quadA (P : Params) : ℝ :=
  P.δ * P.β ^ 2 * (P.μ + P.μ')

/-- **Middle coefficient of the endemic quadratic.**
`ℬ = β (δ μ (μ + μ') + μ (μ + μ' + α) - δ β Λ)`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Eq. (9), first form. -/
noncomputable def quadB (P : Params) : ℝ :=
  P.β * (P.δ * P.μ * (P.μ + P.μ') + P.μ * P.exitRate - P.δ * P.β * P.Λ)

/-- **Constant coefficient of the endemic quadratic.** `𝒞 = μ² (μ + μ' + α) (1 - R₀)`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Eq. (10). -/
noncomputable def quadC (P : Params) : ℝ :=
  P.μ ^ 2 * P.exitRate * (1 - reproductionNumber P)

/-- **The equilibrium with total infected level `I`.** `S = (1 - υ) Λ / (μ + β I)`,
`I₁ = β Λ (1 - υ) I / ((μ + β I) γ)`, `S₁ = (υ Λ + α I) / (μ + δ β I)` and
`I₂ = δ β (υ Λ + α I) I / ((μ + δ β I) γ)`, with `γ = μ + μ' + α`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3, Eq. (4), and Theorem 3. -/
noncomputable def endemicState (P : Params) (I : ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim
    ![P.β * P.Λ * (1 - P.υ) * I / ((P.μ + P.β * I) * P.exitRate),
      P.δ * P.β * (P.υ * P.Λ + P.α * I) * I / ((P.μ + P.δ * P.β * I) * P.exitRate)]
    ![(1 - P.υ) * P.Λ / (P.μ + P.β * I), (P.υ * P.Λ + P.α * I) / (P.μ + P.δ * P.β * I)]

/-- **The endemic infected level.** `I⁽¹⁾ = -2 𝒞 / (ℬ + √(ℬ² - 4 𝒜 𝒞))`, with
`𝒜 = quadA P`, `ℬ = quadB P` and `𝒞 = quadC P`. For admissible parameters with `R₀ > 1` it is
a positive root of `𝒜 I² + ℬ I + 𝒞 = 0` (`endemicLevel_pos_and_root`), and it equals the
source's `(-ℬ + √(ℬ² - 4 𝒜 𝒞)) / (2 𝒜)` when moreover `𝒜 > 0`
(`endemicLevel_eq_quadratic_formula`); the rationalized form also covers `𝒜 = 0` (derived).

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 4.1, Eq. (14). -/
noncomputable def endemicLevel (P : Params) : ℝ :=
  -2 * quadC P / (quadB P + Real.sqrt (quadB P ^ 2 - 4 * quadA P * quadC P))

private theorem quad_eq (hP : P.Valid) (I : ℝ) :
    quadA P * I ^ 2 + quadB P * I + quadC P =
      (P.μ + P.β * I) * (P.μ + P.δ * P.β * I) * P.exitRate -
        P.β * P.Λ * (1 - P.υ) * (P.μ + P.δ * P.β * I) -
        P.δ * P.β * (P.υ * P.Λ + P.α * I) * (P.μ + P.β * I) := by
  have hμ := hP.μ_pos.ne'
  have hγ := (exitRate_pos hP).ne'
  simp only [quadA, quadB, quadC, reproductionNumber]
  field_simp
  simp only [Params.exitRate]
  ring

/-- **Equilibria with infected individuals.** For admissible parameters `P`, an equilibrium `x`
(`field P x = 0`) with total infected level `I = I₁ + I₂ > 0` is `endemicState P I`, and `I` is
a root of `𝒜 I² + ℬ I + 𝒞 = 0` (with `𝒜 = quadA P`, `ℬ = quadB P`, `𝒞 = quadC P`).

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Eqs. (4) and (7). -/
theorem eq_endemicState_of_field_eq_zero (hP : P.Valid) {x : Fin 2 ⊕ Fin 2 → ℝ}
    (hx : field P x = 0) (hI : 0 < infected x) :
    x = endemicState P (infected x) ∧
      quadA P * infected x ^ 2 + quadB P * infected x + quadC P = 0 := by
  have hμ := hP.μ_pos
  have hγ := exitRate_pos hP
  set I := infected x with hIdef
  have hD1 : 0 < P.μ + P.β * I := by have := mul_nonneg hP.β_nonneg hI.le; linarith
  have hD2 : 0 < P.μ + P.δ * P.β * I := by
    have := mul_nonneg (mul_nonneg hP.δ_nonneg hP.β_nonneg) hI.le; linarith
  have h0 := congrFun hx (.inl 0)
  have h1 := congrFun hx (.inl 1)
  have h2 := congrFun hx (.inr 0)
  have h3 := congrFun hx (.inr 1)
  rw [field_inl_zero, ← hIdef, Pi.zero_apply] at h0
  rw [field_inl_one, ← hIdef, Pi.zero_apply] at h1
  rw [field_inr_zero, ← hIdef, Pi.zero_apply] at h2
  rw [field_inr_one, ← hIdef, Pi.zero_apply] at h3
  have hS : x (.inr 0) * (P.μ + P.β * I) = (1 - P.υ) * P.Λ := by linear_combination -h2
  have hS₁ : x (.inr 1) * (P.μ + P.δ * P.β * I) = P.υ * P.Λ + P.α * I := by
    linear_combination -h3
  have hI₁ : x (.inl 0) * ((P.μ + P.β * I) * P.exitRate) = P.β * P.Λ * (1 - P.υ) * I := by
    linear_combination (-(P.μ + P.β * I)) * h0 + P.β * I * hS
  have hI₂ : x (.inl 1) * ((P.μ + P.δ * P.β * I) * P.exitRate) =
      P.δ * P.β * (P.υ * P.Λ + P.α * I) * I := by
    linear_combination (-(P.μ + P.δ * P.β * I)) * h1 + P.δ * P.β * I * hS₁
  have hsum : I = x (.inl 0) + x (.inl 1) := rfl
  refine ⟨?_, ?_⟩
  · funext i
    revert i
    refine forall_sum_fin_two.2 ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [endemicState, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · rw [eq_div_iff (mul_pos hD1 hγ).ne']; exact hI₁
    · rw [eq_div_iff (mul_pos hD2 hγ).ne']; exact hI₂
    · rw [eq_div_iff hD1.ne']; exact hS
    · rw [eq_div_iff hD2.ne']; exact hS₁
  · rw [quad_eq hP]
    have key : I * ((P.μ + P.β * I) * (P.μ + P.δ * P.β * I) * P.exitRate -
        P.β * P.Λ * (1 - P.υ) * (P.μ + P.δ * P.β * I) -
        P.δ * P.β * (P.υ * P.Λ + P.α * I) * (P.μ + P.β * I)) = 0 := by
      linear_combination (P.μ + P.β * I) * (P.μ + P.δ * P.β * I) * P.exitRate * hsum +
        (P.μ + P.δ * P.β * I) * hI₁ + (P.μ + P.β * I) * hI₂
    exact (mul_eq_zero.1 key).resolve_left hI.ne'

/-- **Positive roots give equilibria.** For admissible parameters `P` and a root `I > 0` of
`𝒜 I² + ℬ I + 𝒞 = 0` (with `𝒜 = quadA P`, `ℬ = quadB P`, `𝒞 = quadC P`), the state
`endemicState P I` is an equilibrium (`field P (endemicState P I) = 0`) with total infected
level `I`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Eqs. (4) and (7). -/
theorem field_endemicState (hP : P.Valid) {I : ℝ} (hI : 0 < I)
    (hq : quadA P * I ^ 2 + quadB P * I + quadC P = 0) :
    field P (endemicState P I) = 0 ∧ infected (endemicState P I) = I := by
  have hμ := hP.μ_pos
  have hγ := exitRate_pos hP
  have hD1 : 0 < P.μ + P.β * I := by have := mul_nonneg hP.β_nonneg hI.le; linarith
  have hD2 : 0 < P.μ + P.δ * P.β * I := by
    have := mul_nonneg (mul_nonneg hP.δ_nonneg hP.β_nonneg) hI.le; linarith
  have hD1' := hD1.ne'
  have hD2' := hD2.ne'
  rw [quad_eq hP] at hq
  have hinf : infected (endemicState P I) = I := by
    simp only [infected, endemicState, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_add_div _ _ (mul_pos hD1 hγ).ne' (mul_pos hD2 hγ).ne',
      div_eq_iff (mul_pos (mul_pos hD1 hγ) (mul_pos hD2 hγ)).ne']
    linear_combination (-(P.exitRate * I)) * hq
  refine ⟨?_, hinf⟩
  funext i
  revert i
  refine forall_sum_fin_two.2 ⟨?_, ?_, ?_, ?_⟩
  · rw [field_inl_zero, hinf, Pi.zero_apply]
    simp only [endemicState, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
    field_simp
    ring
  · rw [field_inl_one, hinf, Pi.zero_apply]
    simp only [endemicState, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    field_simp
    ring
  · rw [field_inr_zero, hinf, Pi.zero_apply]
    simp only [endemicState, Sum.elim_inr, Matrix.cons_val_zero]
    field_simp
    ring
  · rw [field_inr_one, hinf, Pi.zero_apply]
    simp only [endemicState, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination -(div_mul_cancel₀ (P.υ * P.Λ + P.α * I) hD2')

private theorem β_pos_of_one_lt (h : 1 < reproductionNumber P) : 0 < P.β ∨ P.β < 0 := by
  rcases lt_trichotomy P.β 0 with h' | h' | h'
  · exact Or.inr h'
  · exfalso
    have : reproductionNumber P = 0 := by simp [reproductionNumber, h']
    linarith
  · exact Or.inl h'

private theorem quadC_neg (hP : P.Valid) (h : 1 < reproductionNumber P) : quadC P < 0 := by
  have := exitRate_pos hP
  have : 0 < P.μ ^ 2 := by have := hP.μ_pos; positivity
  unfold quadC
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **The endemic level is a positive root.** For admissible parameters `P` with `R₀ > 1`,
`I⁽¹⁾ = endemicLevel P` is positive and solves `𝒜 I² + ℬ I + 𝒞 = 0` (with `𝒜 = quadA P`,
`ℬ = quadB P`, `𝒞 = quadC P`).

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Theorem 3, and
Eq. (14). -/
theorem endemicLevel_pos_and_root (hP : P.Valid) (h : 1 < reproductionNumber P) :
    0 < endemicLevel P ∧
      quadA P * endemicLevel P ^ 2 + quadB P * endemicLevel P + quadC P = 0 := by
  have hμ := hP.μ_pos
  have hγ := exitRate_pos hP
  have hβ : 0 < P.β := (β_pos_of_one_lt h).resolve_right (not_lt.2 hP.β_nonneg)
  have hC := quadC_neg hP h
  have hA : 0 ≤ quadA P := by
    have := hP.δ_nonneg; have := hP.μ'_nonneg
    unfold quadA; positivity
  set s := Real.sqrt (quadB P ^ 2 - 4 * quadA P * quadC P) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = quadB P ^ 2 - 4 * quadA P * quadC P :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (quadB P)])
  have hBs : 0 < quadB P + s := by
    by_cases hB : 0 < quadB P
    · linarith
    · push Not at hB
      have hApos : 0 < quadA P := by
        rcases hA.lt_or_eq with h1 | h1
        · exact h1
        · exfalso
          have hδ0 : P.δ = 0 := by
            have hb : 0 < P.β ^ 2 * (P.μ + P.μ') := by
              have := hP.μ'_nonneg; positivity
            unfold quadA at h1
            nlinarith
          have : 0 < quadB P := by
            unfold quadB
            rw [hδ0]
            simp only [zero_mul, sub_zero, zero_add]
            positivity
          linarith
      nlinarith [mul_pos hApos (neg_pos.2 hC)]
  have hlev : endemicLevel P = -2 * quadC P / (quadB P + s) := rfl
  refine ⟨by rw [hlev]; exact div_pos (by linarith) hBs, ?_⟩
  rw [hlev]
  set I := -2 * quadC P / (quadB P + s) with hIdef
  have hI : I * (quadB P + s) = -2 * quadC P := div_mul_cancel₀ _ hBs.ne'
  have key : (quadB P + s) ^ 2 * (quadA P * I ^ 2 + quadB P * I + quadC P) = 0 := by
    linear_combination (quadA P * (I * (quadB P + s) - 2 * quadC P) +
      quadB P * (quadB P + s)) * hI + quadC P * hss
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 hBs.ne')

/-- **The quadratic formula for `I⁽¹⁾`.** For admissible parameters `P` with `R₀ > 1` and
`𝒜 > 0` (with `𝒜 = quadA P`, `ℬ = quadB P`, `𝒞 = quadC P`),
`endemicLevel P = (-ℬ + √(ℬ² - 4 𝒜 𝒞)) / (2 𝒜)`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 4.1, Eq. (14). -/
theorem endemicLevel_eq_quadratic_formula (hP : P.Valid) (h : 1 < reproductionNumber P)
    (hA : 0 < quadA P) :
    endemicLevel P =
      (-quadB P + Real.sqrt (quadB P ^ 2 - 4 * quadA P * quadC P)) / (2 * quadA P) := by
  have hC := quadC_neg hP h
  set s := Real.sqrt (quadB P ^ 2 - 4 * quadA P * quadC P) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = quadB P ^ 2 - 4 * quadA P * quadC P :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (quadB P), mul_pos hA (neg_pos.2 hC)])
  have hBs : 0 < quadB P + s := by
    nlinarith [mul_pos hA (neg_pos.2 hC), sq_nonneg (quadB P + s), sq_nonneg (quadB P)]
  change -2 * quadC P / (quadB P + s) = _
  rw [div_eq_div_iff hBs.ne' (by positivity)]
  linear_combination (-1) * hss

private theorem quad_pos_of_le_one (hP : P.Valid) (h : reproductionNumber P ≤ 1) {I : ℝ}
    (hI : 0 < I) : 0 < quadA P * I ^ 2 + quadB P * I + quadC P := by
  have hμ := hP.μ_pos
  have hγ := exitRate_pos hP
  have hA : 0 ≤ quadA P := by
    have := hP.δ_nonneg; have := hP.μ'_nonneg
    unfold quadA; positivity
  have hC : 0 ≤ quadC P := by
    unfold quadC
    have : 0 < P.μ ^ 2 := by positivity
    have := sub_nonneg.2 h
    positivity
  have hX : P.Λ * P.β * (P.δ * P.υ + 1 - P.υ) ≤ P.μ * P.exitRate := by
    have := h
    unfold reproductionNumber at this
    rwa [div_le_one (mul_pos hμ hγ)] at this
  have hδΛ : P.δ * P.β * P.Λ ≤ P.Λ * P.β * (P.δ * P.υ + 1 - P.υ) := by
    have : 0 ≤ P.Λ * P.β * ((1 - P.υ) * (1 - P.δ)) := by
      have := hP.Λ_nonneg; have := hP.β_nonneg
      have := sub_nonneg.2 hP.υ_le_one; have := sub_nonneg.2 hP.δ_le_one
      positivity
    nlinarith
  rcases hP.β_nonneg.lt_or_eq with hβ | hβ
  · have hB : 0 < quadB P := by
      unfold quadB
      have hpos : 0 < P.δ * P.μ * (P.μ + P.μ') + P.μ * P.exitRate - P.δ * P.β * P.Λ := by
        rcases hP.δ_nonneg.lt_or_eq with hδ | hδ
        · have : 0 < P.δ * P.μ * (P.μ + P.μ') := by
            have := hP.μ'_nonneg; positivity
          linarith
        · rw [← hδ]
          nlinarith [mul_pos hμ hγ]
      positivity
    have : 0 ≤ quadA P * I ^ 2 := by positivity
    nlinarith
  · have hC' : 0 < quadC P := by
      unfold quadC
      have : reproductionNumber P = 0 := by simp [reproductionNumber, ← hβ]
      rw [this]
      positivity
    have hB : quadB P = 0 := by simp [quadB, ← hβ]
    have : 0 ≤ quadA P * I ^ 2 := by positivity
    rw [hB]
    linarith

/-- **Existence of an endemic equilibrium.** For admissible parameters `P`, there is an
equilibrium `x` (`field P x = 0`) with total infected level `I₁ + I₂ > 0` iff `R₀ > 1`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Theorem 3. -/
theorem exists_endemic_iff (hP : P.Valid) :
    (∃ x : Fin 2 ⊕ Fin 2 → ℝ, field P x = 0 ∧ 0 < infected x) ↔ 1 < reproductionNumber P := by
  constructor
  · rintro ⟨x, hx, hI⟩
    by_contra h
    push Not at h
    have := (eq_endemicState_of_field_eq_zero hP hx hI).2
    linarith [quad_pos_of_le_one hP h hI]
  · intro h
    obtain ⟨hpos, hroot⟩ := endemicLevel_pos_and_root hP h
    obtain ⟨hf, hinf⟩ := field_endemicState hP hpos hroot
    exact ⟨_, hf, by rw [hinf]; exact hpos⟩

/-- **Uniqueness of the endemic equilibrium.** For admissible parameters `P` with `R₀ > 1`,
`e⁽¹⁾ = endemicState P (endemicLevel P)` is an equilibrium with total infected level
`endemicLevel P > 0`, and every equilibrium `x` (`field P x = 0`) with `I₁ + I₂ > 0` equals it.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Theorem 3. -/
theorem endemic_unique (hP : P.Valid) (h : 1 < reproductionNumber P) :
    field P (endemicState P (endemicLevel P)) = 0 ∧
      infected (endemicState P (endemicLevel P)) = endemicLevel P ∧ 0 < endemicLevel P ∧
      ∀ x : Fin 2 ⊕ Fin 2 → ℝ, field P x = 0 → 0 < infected x →
        x = endemicState P (endemicLevel P) := by
  obtain ⟨hpos, hroot⟩ := endemicLevel_pos_and_root hP h
  obtain ⟨hf, hinf⟩ := field_endemicState hP hpos hroot
  refine ⟨hf, hinf, hpos, fun x hx hI => ?_⟩
  obtain ⟨hxe, hq⟩ := eq_endemicState_of_field_eq_zero hP hx hI
  have hC := quadC_neg hP h
  have hA : 0 ≤ quadA P := by
    have := hP.δ_nonneg; have := hP.μ'_nonneg; have := hP.μ_pos
    unfold quadA; positivity
  have heq : infected x = endemicLevel P := by
    set J := infected x
    set L := endemicLevel P
    have key : (J - L) * (quadA P * (J + L) + quadB P) = 0 := by
      linear_combination hq - hroot
    rcases mul_eq_zero.1 key with h1 | h1
    · linarith
    · exfalso
      have : quadC P = quadA P * J * L := by linear_combination hq - J * h1
      nlinarith [mul_nonneg (mul_nonneg hA hI.le) hpos.le]
  rw [hxe, heq]

/-- **Endemic equilibria lie in `Ω`.** For admissible parameters `P`, an equilibrium `x`
(`field P x = 0`) with total infected level `I₁ + I₂ > 0` has nonnegative entries and total
population `N = (Λ - μ' I) / μ ≤ Λ / μ`, with `I = I₁ + I₂`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Theorem 3, with
Theorem 1; derived. -/
theorem endemic_mem_invariantRegion (hP : P.Valid) {x : Fin 2 ⊕ Fin 2 → ℝ}
    (hx : field P x = 0) (hI : 0 < infected x) :
    x ∈ invariantRegion P ∧ totalPopulation x = (P.Λ - P.μ' * infected x) / P.μ := by
  have hμ := hP.μ_pos
  have hγ := exitRate_pos hP
  have hN : totalPopulation x = (P.Λ - P.μ' * infected x) / P.μ := by
    have h0 := sum_field P x
    rw [hx] at h0
    simp only [Pi.zero_apply, Finset.sum_const_zero] at h0
    rw [eq_div_iff hμ.ne']
    linarith
  refine ⟨⟨fun i => ?_, ?_⟩, hN⟩
  · obtain ⟨hxe, -⟩ := eq_endemicState_of_field_eq_zero hP hx hI
    have hD1 : 0 < P.μ + P.β * infected x := by
      have := mul_nonneg hP.β_nonneg hI.le; linarith
    have hD2 : 0 < P.μ + P.δ * P.β * infected x := by
      have := mul_nonneg (mul_nonneg hP.δ_nonneg hP.β_nonneg) hI.le; linarith
    have := hP.Λ_nonneg; have := hP.β_nonneg; have := hP.δ_nonneg; have := hP.α_nonneg
    have := hP.υ_nonneg; have := sub_nonneg.2 hP.υ_le_one
    rw [hxe]
    revert i
    refine forall_sum_fin_two.2 ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [endemicState, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply] <;>
      positivity
  · rw [hN]
    have := mul_nonneg hP.μ'_nonneg hI.le
    exact div_le_div_of_nonneg_right (by linarith) hμ.le

/-- **When every entry is positive.** For admissible parameters `P` with `α > 0` and an
equilibrium `x` (`field P x = 0`) with total infected level `I₁ + I₂ > 0`, all four entries of
`x` are positive iff `υ < 1` and `δ > 0`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Theorem 3 (the
source's "positive" endemic equilibrium); derived. -/
theorem endemic_pos_iff (hP : P.Valid) (hα : 0 < P.α) {x : Fin 2 ⊕ Fin 2 → ℝ}
    (hx : field P x = 0) (hI : 0 < infected x) :
    (∀ i, 0 < x i) ↔ P.υ < 1 ∧ 0 < P.δ := by
  have hμ := hP.μ_pos
  have hγ := exitRate_pos hP
  obtain ⟨hxe, -⟩ := eq_endemicState_of_field_eq_zero hP hx hI
  have hR : 1 < reproductionNumber P := (exists_endemic_iff hP).1 ⟨x, hx, hI⟩
  have hβ : 0 < P.β := (β_pos_of_one_lt hR).resolve_right (not_lt.2 hP.β_nonneg)
  have hΛ : 0 < P.Λ := by
    rcases hP.Λ_nonneg.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have : reproductionNumber P = 0 := by simp [reproductionNumber, ← h']
      linarith
  set I := infected x with hIdef
  have hD1 : 0 < P.μ + P.β * I := by have := mul_nonneg hP.β_nonneg hI.le; linarith
  have hD2 : 0 < P.μ + P.δ * P.β * I := by
    have := mul_nonneg (mul_nonneg hP.δ_nonneg hP.β_nonneg) hI.le; linarith
  have hυΛ : 0 < P.υ * P.Λ + P.α * I := by
    have := mul_nonneg hP.υ_nonneg hΛ.le; have := mul_pos hα hI; linarith
  rw [hxe, forall_sum_fin_two]
  simp only [endemicState, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    refine ⟨?_, ?_⟩
    · by_contra hυ
      push Not at hυ
      have : 1 - P.υ = 0 := by linarith [hP.υ_le_one]
      rw [this] at h1
      simp at h1
    · by_contra hδ
      push Not at hδ
      have : P.δ = 0 := le_antisymm hδ hP.δ_nonneg
      rw [this] at h2
      simp at h2
  · rintro ⟨hυ, hδ⟩
    have h1υ : 0 < 1 - P.υ := by linarith
    refine ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- **Vanishing entries at the boundary.** For admissible parameters `P` and an equilibrium `x`
(`field P x = 0`) with total infected level `I₁ + I₂ > 0`: if `υ = 1`, then `S = 0` and
`I₁ = 0` (`x (.inr 0) = 0` and `x (.inl 0) = 0`); if `δ = 0`, then `I₂ = x (.inl 1) = 0`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Theorem 3 (the
source's "positive" endemic equilibrium); derived. -/
theorem endemic_eq_zero_of_boundary (hP : P.Valid) {x : Fin 2 ⊕ Fin 2 → ℝ}
    (hx : field P x = 0) (hI : 0 < infected x) :
    (P.υ = 1 → x (.inr 0) = 0 ∧ x (.inl 0) = 0) ∧ (P.δ = 0 → x (.inl 1) = 0) := by
  obtain ⟨hxe, -⟩ := eq_endemicState_of_field_eq_zero hP hx hI
  refine ⟨fun hυ => ?_, fun hδ => ?_⟩
  · rw [hxe]
    simp [endemicState, hυ]
  · rw [hxe]
    simp [endemicState, hδ]

/-- **`R₀` and vaccination.** For any parameters `P`,
`R₀ = Λ β / (μ (μ + μ' + α)) · (1 - υ (1 - δ))`: vaccination enters `R₀` only through the
factor `1 - υ (1 - δ)`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.1, Eq. (6). -/
theorem reproductionNumber_eq_mul (P : Params) :
    reproductionNumber P = P.Λ * P.β / (P.μ * P.exitRate) * (1 - P.υ * (1 - P.δ)) := by
  unfold reproductionNumber
  ring

/-- **The second form of `ℬ`.** For admissible parameters `P` with `R₀ ≠ 0`,
`ℬ = β (β Λ ((1 - δ) (1 - υ) + δ (1 - R₀)) + R₀ μ δ (μ + μ')) / R₀`, with `ℬ = quadB P`.

Source: Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 3.2, Eq. (9), second form. -/
theorem quadB_eq (hP : P.Valid) (h : reproductionNumber P ≠ 0) :
    quadB P = P.β * (P.β * P.Λ * ((1 - P.δ) * (1 - P.υ) + P.δ * (1 - reproductionNumber P)) +
      reproductionNumber P * P.μ * P.δ * (P.μ + P.μ')) / reproductionNumber P := by
  have hμ := hP.μ_pos.ne'
  have hγ := (exitRate_pos hP).ne'
  rw [eq_div_iff h]
  have hR : reproductionNumber P * (P.μ * P.exitRate) = P.Λ * P.β * (P.δ * P.υ + 1 - P.υ) := by
    unfold reproductionNumber
    field_simp
  unfold quadB
  linear_combination P.β * hR

/-- **Bounded solutions and the reproduction threshold for the vaccinated SISI model.**
Assume positive recruitment, natural and disease mortality, recovery and transmission rates,
with vaccinated fraction `υ` and susceptibility factor `δ` in `[0, 1]`.

* Each nonnegative initial state has a unique solution for `t ≥ 0`. Its sup norm is at most
  `max (N(0)) (Λ / μ)`, and the nonnegative region `Ω` with `N ≤ Λ / μ` is forward invariant.
* The only equilibrium with `I₁ + I₂ = 0` is `dfe P`. It is locally asymptotically stable
  for `R₀ < 1` and not Lyapunov stable for `R₀ > 1`, where `R₀ = reproductionNumber P`.
* An equilibrium with `I₁ + I₂ > 0` exists iff `R₀ > 1`. Then it is uniquely
  `endemicState P (endemicLevel P)` with infected level `endemicLevel P > 0`.

Corollary of `exists_isForwardSolution`, `isForwardSolution_unique`,
`norm_le_of_isForwardSolution`, `mem_invariantRegion`, `field_dfe`, `eq_dfe_of_field_eq_zero`,
`dfe_locallyAsymptoticallyStable`, `not_isLyapunovStable_dfe`, `exists_endemic_iff` and
`endemic_unique` above. -/
theorem solution_bounds_and_equilibrium_threshold (hΛ : 0 < P.Λ) (hμ : 0 < P.μ)
    (hμ' : 0 < P.μ') (hα : 0 < P.α) (hβ : 0 < P.β) (hδ : P.δ ∈ Set.Icc 0 1)
    (hυ : P.υ ∈ Set.Icc 0 1) :
    (∀ x₀ : Fin 2 ⊕ Fin 2 → ℝ, 0 ≤ x₀ → ∃ x : ℝ → Fin 2 ⊕ Fin 2 → ℝ,
      x 0 = x₀ ∧ IsForwardSolution (field P) x ∧
      ∀ y, IsForwardSolution (field P) y → y 0 = x₀ → ∀ t, 0 ≤ t → y t = x t) ∧
    (∀ x, IsForwardSolution (field P) x → 0 ≤ x 0 → ∀ t, 0 ≤ t →
      ‖x t‖ ≤ max (totalPopulation (x 0)) (P.Λ / P.μ)) ∧
    (∀ x, IsForwardSolution (field P) x → x 0 ∈ invariantRegion P → ∀ t, 0 ≤ t →
      x t ∈ invariantRegion P) ∧
    field P (dfe P) = 0 ∧
    (∀ x, field P x = 0 → infected x = 0 → x = dfe P) ∧
    (reproductionNumber P < 1 → IsLyapunovStable (field P) (dfe P) ∧
      ∃ r > 0, ∀ x, IsForwardSolution (field P) x → ‖x 0 - dfe P‖ < r →
        Tendsto x atTop (𝓝 (dfe P))) ∧
    (1 < reproductionNumber P → ¬ IsLyapunovStable (field P) (dfe P)) ∧
    ((∃ x, field P x = 0 ∧ 0 < infected x) ↔ 1 < reproductionNumber P) ∧
    (1 < reproductionNumber P → field P (endemicState P (endemicLevel P)) = 0 ∧
      infected (endemicState P (endemicLevel P)) = endemicLevel P ∧ 0 < endemicLevel P ∧
      ∀ x, field P x = 0 → 0 < infected x → x = endemicState P (endemicLevel P)) := by
  have hP : P.Valid := ⟨hΛ.le, hμ, hμ'.le, hα.le, hβ.le, hδ.1, hδ.2, hυ.1, hυ.2⟩
  refine ⟨?_, fun _ hx h₀ _ ht => norm_le_of_isForwardSolution hP hx h₀ ht,
    fun _ hx h₀ _ ht => mem_invariantRegion hP hx h₀ ht, field_dfe hP,
    fun _ hx hI => eq_dfe_of_field_eq_zero hP hx hI, dfe_locallyAsymptoticallyStable hP,
    not_isLyapunovStable_dfe hP, exists_endemic_iff hP, endemic_unique hP⟩
  intro x₀ h₀
  obtain ⟨x, hx₀, hx⟩ := exists_isForwardSolution hP h₀
  exact ⟨x, hx₀, hx, fun _ hy hy₀ _ ht => isForwardSolution_unique P hy hx (hy₀.trans hx₀.symm) ht⟩

end Domains.Biology.Epidemiology.SISIReinfectionVaccination
