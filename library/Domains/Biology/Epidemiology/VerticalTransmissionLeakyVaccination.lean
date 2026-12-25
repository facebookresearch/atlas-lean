/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.PolyhedralInvariant
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Reproduction number with vertical transmission and leaky vaccination

The SVEILR mumps model of Li, Liu and Wang (2018) splits a population of constant size, with
equal birth and death rate `μ`, into the fractions `S` (susceptible), `V` (vaccinated), `E`
(exposed), `I` (severe infectious), `L` (mild infectious) and `R` (recovered). A fraction `ρ` of
the offspring of exposed parents is born exposed (vertical transmission), susceptible and
exposed individuals are vaccinated at the rates `ε` and `ε₁`, vaccine protection wanes at the
rate `ω` (the source's `λ`), and vaccinated individuals are infected at the reduced rate `κ β`
(a leaky vaccine). The first five equations do not involve `R` (Eq. (2) of the source).

## Main results

All results hold for admissible parameters (`Params.IsAdmissible`).

* `field`, `IsSolution`, `IsFullSolution`: the model of Eqs. (1) and (2);
  `IsFullSolution.total_eq_one`: the total population stays `1` when it starts at `1`.
* `IsSolution.mem_feasible`, `exists_isSolution`, `IsSolution.eqOn`: the region `Ω`
  (`feasible`) is positively invariant, and every state of `Ω` has a unique forward solution.
* `dfe`, `field_dfe`, `eq_dfe_of_field_eq_zero`: the disease-free equilibrium `P₀` of Eq. (3).
* `ngmF`, `ngmV`, `field_infected`, `hasFDerivAt_newInfections`, `hasFDerivAt_transfers`: the
  next-generation splitting; `ngm_eq`: `F V⁻¹` has rank at most one, with `(E, E)` entry `R₀`;
  `R0_eq_ngm`: `ρ(F V⁻¹) = R_E + R_I + R_L` (Eq. (4)).
* `RE_lt_one`: `R_E < 1`, so vertical transmission alone cannot sustain the infection;
  `susceptiblePool_strictAntiOn`, `R0_strictAntiOn`: for `κ < 1`, the pool `S₀ + κ V₀` strictly
  decreases in `ε`, and when `β > 0` as well, `R₀` strictly decreases in `ε`.
* Theorem 1: `isHurwitz_dfeJacobian_iff` (the linearized threshold), `dfe_decay_of_R0_lt_one`
  (local exponential stability for `R₀ < 1`), `dfe_unstable_of_one_lt_R0` and `dfe_unstable`
  (instability for `R₀ > 1`).
* Proposition 1: `one_lt_R0_of_endemic`, `eq_dfe_of_R0_le_one` (for `R₀ ≤ 1`, `P₀` is the only
  equilibrium in `Ω`) and `existsUnique_endemic` (for `R₀ > 1`, exactly one equilibrium in `Ω`
  has `E > 0`).

Theorem 2, the global stability of `P₀` for `R₀ ≤ 1` (`dfe_globallyStable`), is proved in
`Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationStability`. Theorem 3, on
global stability of the endemic equilibrium (`endemic_globallyStable`), is proved in
`Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationEndemicGloballyStable`.

## Proofs

Positive invariance is Nagumo's criterion for the solid simplex
(`MathlibExt.Analysis.ODE.mem_solidSimplex_of_hasDerivAt`). The threshold statements combine
`Domains.Biology.Epidemiology.NextGenerationMatrix`, with `V` a nonsingular M-matrix and the
uninfected block Hurwitz by `Domains.Biology.Dynamics.PlanarStability`, with an explicit
computation of `V⁻¹`. For instability, the weighted sum `E + w₂ I + w₃ L`, with weights from a
positive left subeigenvector of `F - V`, grows exponentially while a solution stays near `P₀`.
At an equilibrium with `E > 0`, the balance of `S`, `V` and `E` and the `V`-equation give
`S + κ V < S₀ + κ V₀`, which forces `R₀ > 1`. For `R₀ > 1` the equilibria with `E > 0` lie on a
line on which the `V`-equation is a convex quadratic in `V`; it has exactly one root with
`V ≥ 0` and `E > 0`, found by the intermediate value theorem.

## References

* Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
  mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Sections 2–3 and
  Appendices A–B, https://doi.org/10.3390/ijerph15010033.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002),
  29–48.
-/

@[expose] public section

open Matrix Set Filter Topology
open MathlibExt.Biology.Epidemiology MathlibExt.Analysis.ODE

namespace Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination

/-- **Parameters of the vertical-transmission leaky-vaccination model.** The birth and death rate
`μ`, the transmission rate `β`, the fraction `ρ` of the offspring of exposed parents that is born
exposed (vertical transmission), the vaccination rates `ε` of susceptible and `ε₁` of exposed
individuals, the waning rate `ω` of vaccine protection (the source's `λ`), the relative
susceptibility `κ` of vaccinated individuals (leaky vaccine), the progression rate `α` out of `E`,
the severe fraction `γ`, and the recovery rates `δ₁` (severe) and `δ₂` (mild).

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, the parameter list of
Eq. (1). -/
structure Params where
  μ : ℝ
  β : ℝ
  ρ : ℝ
  ε : ℝ
  ε₁ : ℝ
  ω : ℝ
  κ : ℝ
  α : ℝ
  γ : ℝ
  δ₁ : ℝ
  δ₂ : ℝ

/-- **Admissible parameters of the mumps model.** `μ > 0` and `α > 0`; `β`, `ε`, `ε₁`, `ω`, `δ₁`,
`δ₂` are nonnegative; and the fractions `ρ`, `κ`, `γ` lie in `[0, 1]`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, the parameter list of
Eq. (1). -/
structure Params.IsAdmissible (p : Params) : Prop where
  μ_pos : 0 < p.μ
  β_nonneg : 0 ≤ p.β
  ρ_nonneg : 0 ≤ p.ρ
  ρ_le_one : p.ρ ≤ 1
  ε_nonneg : 0 ≤ p.ε
  ε₁_nonneg : 0 ≤ p.ε₁
  ω_nonneg : 0 ≤ p.ω
  κ_nonneg : 0 ≤ p.κ
  κ_le_one : p.κ ≤ 1
  α_pos : 0 < p.α
  γ_nonneg : 0 ≤ p.γ
  γ_le_one : p.γ ≤ 1
  δ₁_nonneg : 0 ≤ p.δ₁
  δ₂_nonneg : 0 ≤ p.δ₂

/-- **State of the reduced mumps model.** A state lists the infected compartments first,
`x (.inl (.inl 0)) = E`, `x (.inl (.inr 0)) = I` and `x (.inl (.inr 1)) = L`, and then the
uninfected ones, `x (.inr 0) = S` and `x (.inr 1) = V`: the block order of the next-generation
matrix.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (2). -/
abbrev State := (Fin 1 ⊕ Fin 2) ⊕ Fin 2 → ℝ

local notation "E[" x "]" => x (Sum.inl (Sum.inl 0))
local notation "I[" x "]" => x (Sum.inl (Sum.inr 0))
local notation "L[" x "]" => x (Sum.inl (Sum.inr 1))
local notation "S[" x "]" => x (Sum.inr 0)
local notation "V[" x "]" => x (Sum.inr 1)

/-- **Vector field of the reduced SVEIL model.** The right-hand side of Eq. (2):
`S' = μ - ρ μ E - β S (I + L) + ω V - (ε + μ) S`, `V' = ε S + ε₁ E - ω V - κ β V (I + L) - μ V`,
`E' = β S (I + L) + κ β V (I + L) + ρ μ E - (α + ε₁ + μ) E`, `I' = α γ E - (δ₁ + μ) I` and
`L' = α (1 - γ) E - (δ₂ + μ) L`. The recovered class `R` of Eq. (1) does not enter.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eqs. (1) and (2). -/
noncomputable def field (p : Params) (x : State) : State :=
  Sum.elim
    (Sum.elim
      ![p.β * S[x] * (I[x] + L[x]) + p.κ * p.β * V[x] * (I[x] + L[x]) + p.ρ * p.μ * E[x] -
          (p.α + p.ε₁ + p.μ) * E[x]]
      ![p.α * p.γ * E[x] - (p.δ₁ + p.μ) * I[x],
        p.α * (1 - p.γ) * E[x] - (p.δ₂ + p.μ) * L[x]])
    ![p.μ - p.ρ * p.μ * E[x] - p.β * S[x] * (I[x] + L[x]) + p.ω * V[x] - (p.ε + p.μ) * S[x],
      p.ε * S[x] + p.ε₁ * E[x] - p.ω * V[x] - p.κ * p.β * V[x] * (I[x] + L[x]) - p.μ * V[x]]

@[simp] private theorem field_E (p : Params) (x : State) :
    field p x (Sum.inl (Sum.inl 0)) = p.β * S[x] * (I[x] + L[x]) +
      p.κ * p.β * V[x] * (I[x] + L[x]) + p.ρ * p.μ * E[x] - (p.α + p.ε₁ + p.μ) * E[x] := rfl

@[simp] private theorem field_I (p : Params) (x : State) :
    field p x (Sum.inl (Sum.inr 0)) = p.α * p.γ * E[x] - (p.δ₁ + p.μ) * I[x] := rfl

@[simp] private theorem field_L (p : Params) (x : State) :
    field p x (Sum.inl (Sum.inr 1)) = p.α * (1 - p.γ) * E[x] - (p.δ₂ + p.μ) * L[x] := rfl

@[simp] private theorem field_S (p : Params) (x : State) :
    field p x (Sum.inr 0) = p.μ - p.ρ * p.μ * E[x] - p.β * S[x] * (I[x] + L[x]) +
      p.ω * V[x] - (p.ε + p.μ) * S[x] := rfl

@[simp] private theorem field_V (p : Params) (x : State) :
    field p x (Sum.inr 1) = p.ε * S[x] + p.ε₁ * E[x] - p.ω * V[x] -
      p.κ * p.β * V[x] * (I[x] + L[x]) - p.μ * V[x] := rfl

private theorem sum_state (x : State) :
    ∑ i, x i = E[x] + I[x] + L[x] + S[x] + V[x] := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  ring

private theorem state_ext {x y : State} (hE : E[x] = E[y]) (hI : I[x] = I[y]) (hL : L[x] = L[y])
    (hS : S[x] = S[y]) (hV : V[x] = V[y]) : x = y := by
  refine funext_iff.2 ?_
  simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two]
  exact ⟨⟨hE, hI, hL⟩, hS, hV⟩

/-- **Balance of the total population.** The rates of the five compartments sum to
`μ - μ (S + V + E + I + L) - δ₁ I - δ₂ L`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (2). -/
theorem sum_field (p : Params) (x : State) :
    ∑ i, field p x i = p.μ - p.μ * ∑ i, x i - p.δ₁ * I[x] - p.δ₂ * L[x] := by
  rw [sum_state, sum_state]
  simp only [field_E, field_I, field_L, field_S, field_V]
  ring

/-- **The vector field is continuously differentiable.** `field p` is `C¹` on the state space: each
component is a polynomial in the state.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (2). -/
theorem contDiff_field (p : Params) : ContDiff ℝ 1 (field p) := by
  refine contDiff_pi.2 ?_
  simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, field_E, field_I, field_L, field_S,
      field_V]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> fun_prop

/-- **Feasible region of the mumps model.** The region `Ω` of states with nonnegative compartments
and `S + V + E + I + L ≤ 1`, the solid simplex of `MathlibExt.Analysis.ODE.solidSimplex`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, the region Ω after
Eq. (2). -/
def feasible : Set State := solidSimplex _

/-- **The vector field points into the feasible region.** For admissible parameters and a state in
`Ω`, the rate of each compartment is nonnegative on the face where that compartment vanishes, and
the total rate is nonpositive on the face `S + V + E + I + L = 1`. On the face `S = 0` this uses
`ρ E ≤ 1`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, the positive
invariance of Ω. -/
theorem field_inward {p : Params} (hp : p.IsAdmissible) :
    ∀ x ∈ feasible, (∀ i, x i = 0 → 0 ≤ field p x i) ∧
      (∑ i, x i = 1 → ∑ i, field p x i ≤ 0) := by
  intro x ⟨hx0, hx1⟩
  have hE1 : E[x] ≤ 1 := (Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ _)).trans hx1
  have hρE : p.ρ * E[x] ≤ 1 := by nlinarith [hp.ρ_nonneg, hp.ρ_le_one, hx0 (Sum.inl (Sum.inl 0))]
  have hE := hx0 (Sum.inl (Sum.inl 0)); have hI := hx0 (Sum.inl (Sum.inr 0))
  have hL := hx0 (Sum.inl (Sum.inr 1)); have hS := hx0 (Sum.inr 0); have hV := hx0 (Sum.inr 1)
  have := hp.β_nonneg; have := hp.κ_nonneg; have := hp.α_pos; have := hp.γ_nonneg
  have := hp.γ_le_one; have := hp.ε_nonneg; have := hp.ε₁_nonneg; have := hp.ω_nonneg
  have := hp.μ_pos
  refine ⟨?_, fun hsum => ?_⟩
  · simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, field_E, field_I, field_L,
      field_S, field_V]
    refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩ <;> rw [h]
    · have h1 := mul_nonneg (mul_nonneg hp.β_nonneg hS) (add_nonneg hI hL)
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg) hV) (add_nonneg hI hL)
      linarith
    · have := mul_nonneg (mul_nonneg hp.α_pos.le hp.γ_nonneg) hE
      linarith
    · have := mul_nonneg (mul_nonneg hp.α_pos.le (sub_nonneg.2 hp.γ_le_one)) hE
      linarith
    · nlinarith
    · nlinarith
  · rw [sum_field, hsum]
    have := hx0 (Sum.inl (Sum.inr 0)); have := hx0 (Sum.inl (Sum.inr 1))
    nlinarith [hp.δ₁_nonneg, hp.δ₂_nonneg]

/-- **Forward solution of the reduced model.** `x` has derivative `field p (x t)` at every time
`t ≥ 0`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (2). -/
def IsSolution (p : Params) (x : ℝ → State) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t

/-- **The feasible region is positively invariant.** For admissible parameters, a forward solution
that starts in `Ω` stays in `Ω` for all `t ≥ 0`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, the positive
invariance of Ω. -/
theorem IsSolution.mem_feasible {p : Params} (hp : p.IsAdmissible) {x : ℝ → State}
    (hx : IsSolution p x) (h₀ : x 0 ∈ feasible) {t : ℝ} (ht : 0 ≤ t) : x t ∈ feasible :=
  mem_solidSimplex_of_hasDerivAt (contDiff_field p).locallyLipschitz (field_inward hp) hx h₀ ht

/-- **Forward solutions exist from every feasible state.** For admissible parameters, every state of
`Ω` is the initial value of a forward solution, defined for all `t ≥ 0`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, the positive
invariance of Ω. -/
theorem exists_isSolution {p : Params} (hp : p.IsAdmissible) {x₀ : State} (h₀ : x₀ ∈ feasible) :
    ∃ x : ℝ → State, x 0 = x₀ ∧ IsSolution p x := by
  obtain ⟨x, hx₀, hx⟩ := exists_forward_solution_solidSimplex
    (contDiff_field p).locallyLipschitz (field_inward hp) 0 h₀
  exact ⟨x, hx₀, fun t ht => (hx t ht).2⟩

/-- **Forward uniqueness of solutions.** For admissible parameters, two forward solutions with the
same initial value in `Ω` agree for all `t ≥ 0`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (2). -/
theorem IsSolution.eqOn {p : Params} (hp : p.IsAdmissible) {x y : ℝ → State}
    (hx : IsSolution p x) (hy : IsSolution p y) (h₀ : x 0 ∈ feasible) (hxy : x 0 = y 0) :
    EqOn x y (Ici 0) :=
  eqOn_Ici_of_solidSimplex (contDiff_field p).locallyLipschitz (field_inward hp) hx hy h₀ hxy

/-- **Forward solution of the full SVEILR model.** `x` is a forward solution of the reduced model
and the recovered fraction `r` satisfies `R' = δ₁ I + δ₂ L - μ R` for all `t ≥ 0`: together they
solve Eq. (1).

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (1). -/
def IsFullSolution (p : Params) (x : ℝ → State) (r : ℝ → ℝ) : Prop :=
  IsSolution p x ∧ ∀ t, 0 ≤ t → HasDerivAt r (p.δ₁ * I[x t] + p.δ₂ * L[x t] - p.μ * r t) t

/-- **The total population stays equal to one.** For a forward solution of the full model with
`S + V + E + I + L + R = 1` at `t = 0`, the total is `1` for all `t ≥ 0`: it solves
`N' = μ (1 - N)`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (1) and the
constraint S + V + E + I + L + R = 1. -/
theorem IsFullSolution.total_eq_one {p : Params} {x : ℝ → State} {r : ℝ → ℝ}
    (h : IsFullSolution p x r) (h₀ : ∑ i, x 0 i + r 0 = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, x t i + r t = 1 := by
  set g : ℝ → ℝ := fun s => (∑ i, x s i + r s - 1) * Real.exp (p.μ * s) with hg
  have hderiv : ∀ s, 0 ≤ s → HasDerivAt g 0 s := by
    intro s hs
    have hsum : HasDerivAt (fun s => ∑ i, x s i) (∑ i, field p (x s) i) s :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 (h.1 s hs) i
    have hexp : HasDerivAt (fun s => Real.exp (p.μ * s)) (Real.exp (p.μ * s) * p.μ) s := by
      simpa using ((hasDerivAt_id s).const_mul p.μ).exp
    have := ((hsum.add (h.2 s hs)).sub_const 1).mul hexp
    convert this using 1
    simp only [Pi.add_apply]
    rw [sum_field]
    ring
  have hconst := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := t)
    (fun s hs => (hderiv s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [hg, h₀, sub_self, zero_mul, mul_eq_zero, Real.exp_ne_zero, or_false] at hconst
  linarith

/-- **Disease-free susceptible fraction of the mumps model.** `S₀ = (ω + μ) / (ε + ω + μ)`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (3). -/
noncomputable def S0 (p : Params) : ℝ := (p.ω + p.μ) / (p.ε + p.ω + p.μ)

/-- **Disease-free vaccinated fraction of the mumps model.** `V₀ = ε / (ε + ω + μ)`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (3). -/
noncomputable def V0 (p : Params) : ℝ := p.ε / (p.ε + p.ω + p.μ)

/-- **Disease-free equilibrium of the mumps model.** The state `P₀` with `E = I = L = 0`, `S = S₀`
and `V = V₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (3). -/
noncomputable def dfe (p : Params) : State := Sum.elim 0 ![S0 p, V0 p]

private theorem Params.IsAdmissible.denom_pos {p : Params} (hp : p.IsAdmissible) :
    0 < p.ε + p.ω + p.μ := by
  have := hp.ε_nonneg; have := hp.ω_nonneg; have := hp.μ_pos; linarith

/-- **The disease-free state is an equilibrium.** For admissible parameters the vector field
vanishes at `P₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (3) and
Proposition 1. -/
theorem field_dfe {p : Params} (hp : p.IsAdmissible) : field p (dfe p) = 0 := by
  have hd := hp.denom_pos.ne'
  refine state_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [field_E, field_I, field_L, field_S, field_V, dfe, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, S0, V0] <;> field_simp <;> ring

/-- **The disease-free equilibrium is feasible.** For admissible parameters `P₀` lies in `Ω`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (3). -/
theorem dfe_mem_feasible {p : Params} (hp : p.IsAdmissible) : dfe p ∈ feasible := by
  have hd := hp.denom_pos
  refine ⟨fun i => ?_, ?_⟩
  · revert i
    simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, dfe, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, S0, V0]
    exact ⟨⟨le_rfl, le_rfl, le_rfl⟩, div_nonneg (add_nonneg hp.ω_nonneg hp.μ_pos.le) hd.le,
      div_nonneg hp.ε_nonneg hd.le⟩
  · rw [sum_state]
    simp only [dfe, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, S0, V0, zero_add]
    rw [← add_div, div_le_one hd]
    linarith

/-- **The disease-free equilibrium is the only equilibrium without exposed individuals.** For
admissible parameters, an equilibrium with `E = 0` equals `P₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (3) and
Proposition 1. -/
theorem eq_dfe_of_field_eq_zero {p : Params} (hp : p.IsAdmissible) {x : State}
    (hx : field p x = 0) (hE : E[x] = 0) : x = dfe p := by
  have hd := hp.denom_pos
  have eI := congrFun hx (Sum.inl (Sum.inr 0))
  have eL := congrFun hx (Sum.inl (Sum.inr 1))
  have eS := congrFun hx (Sum.inr 0)
  have eV := congrFun hx (Sum.inr 1)
  simp only [field_I, field_L, field_S, field_V, Pi.zero_apply, hE] at eI eL eS eV
  have ha1 : 0 < p.δ₁ + p.μ := by have := hp.δ₁_nonneg; have := hp.μ_pos; linarith
  have ha2 : 0 < p.δ₂ + p.μ := by have := hp.δ₂_nonneg; have := hp.μ_pos; linarith
  have hI : I[x] = 0 := by nlinarith
  have hL : L[x] = 0 := by nlinarith
  rw [hI, hL] at eS eV
  have hS : S[x] * (p.ε + p.ω + p.μ) = p.ω + p.μ := by
    have : p.μ * (S[x] * (p.ε + p.ω + p.μ) - (p.ω + p.μ)) = 0 := by
      linear_combination (-(p.ω + p.μ)) * eS - p.ω * eV
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.μ_pos.ne'
    · linarith
  have hV : V[x] * (p.ε + p.ω + p.μ) = p.ε := by
    have hωμ : 0 < p.ω + p.μ := by have := hp.ω_nonneg; have := hp.μ_pos; linarith
    have : (p.ω + p.μ) * (V[x] * (p.ε + p.ω + p.μ) - p.ε) = 0 := by
      linear_combination (-(p.ε + p.ω + p.μ)) * eV + p.ε * hS
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hωμ.ne'
    · linarith
  refine state_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [dfe, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, S0, V0]
  · exact hE
  · exact hI
  · exact hL
  · rw [eq_div_iff hd.ne']; exact hS
  · rw [eq_div_iff hd.ne']; exact hV

/-- **Effective susceptible pool.** `S₀ + κ V₀`: the disease-free population weighted by
susceptibility, vaccinated individuals counting with the weight `κ`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
noncomputable def susceptiblePool (p : Params) : ℝ := S0 p + p.κ * V0 p

/-- **Closed form of the effective susceptible pool.** `S₀ + κ V₀ = (ω + μ + κ ε) / (ε + ω + μ)`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem susceptiblePool_eq (p : Params) :
    susceptiblePool p = (p.ω + p.μ + p.κ * p.ε) / (p.ε + p.ω + p.μ) := by
  simp only [susceptiblePool, S0, V0]
  ring

/-- **Vertical reproduction number.** `R_E = ρ μ / (α + ε₁ + μ)`, the vertical-transmission term of
`R₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
noncomputable def RE (p : Params) : ℝ := p.ρ * p.μ / (p.α + p.ε₁ + p.μ)

/-- **Severe-stage reproduction number.**
`R_I = β α γ (ω + μ + κ ε) / ((α + ε₁ + μ) (ε + ω + μ) (δ₁ + μ))`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
noncomputable def RI (p : Params) : ℝ :=
  p.β * p.α * p.γ * (p.ω + p.μ + p.κ * p.ε) /
    ((p.α + p.ε₁ + p.μ) * (p.ε + p.ω + p.μ) * (p.δ₁ + p.μ))

/-- **Mild-stage reproduction number.**
`R_L = β α (1 - γ) (ω + μ + κ ε) / ((α + ε₁ + μ) (ε + ω + μ) (δ₂ + μ))`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
noncomputable def RL (p : Params) : ℝ :=
  p.β * p.α * (1 - p.γ) * (p.ω + p.μ + p.κ * p.ε) /
    ((p.α + p.ε₁ + p.μ) * (p.ε + p.ω + p.μ) * (p.δ₂ + p.μ))

/-- **Basic reproduction number of the mumps model.** `R₀ = R_E + R_I + R_L`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
noncomputable def R0 (p : Params) : ℝ := RE p + RI p + RL p

/-- **The basic reproduction number through the susceptible pool.** For admissible parameters
`R₀ = (ρ μ + β s α (γ / (δ₁ + μ) + (1 - γ) / (δ₂ + μ))) / (α + ε₁ + μ)`, where `s = S₀ + κ V₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem R0_eq {p : Params} (hp : p.IsAdmissible) :
    R0 p = (p.ρ * p.μ + p.β * susceptiblePool p * p.α *
      (p.γ / (p.δ₁ + p.μ) + (1 - p.γ) / (p.δ₂ + p.μ))) / (p.α + p.ε₁ + p.μ) := by
  have hd := hp.denom_pos.ne'
  have h1 : p.δ₁ + p.μ ≠ 0 := by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity
  have h2 : p.δ₂ + p.μ ≠ 0 := by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity
  have hk : p.α + p.ε₁ + p.μ ≠ 0 := by
    have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; positivity
  rw [R0, RE, RI, RL, susceptiblePool_eq]
  field_simp
  ring

/-- **New infections of the next-generation splitting.** For susceptible and vaccinated fractions
`S`, `V` and infected coordinates `y` (`y (.inl 0) = E`, `y (.inr 0) = I`, `y (.inr 1) = L`), the
rates `ℱ = (β (S + κ V) (I + L) + ρ μ E, 0, 0)`: horizontal infections and vertical births all enter
`E`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eqs. (2) and (4). -/
noncomputable def newInfections (p : Params) (S V : ℝ) (y : Fin 1 ⊕ Fin 2 → ℝ) :
    Fin 1 ⊕ Fin 2 → ℝ :=
  Sum.elim ![p.β * (S + p.κ * V) * (y (Sum.inr 0) + y (Sum.inr 1)) + p.ρ * p.μ * y (Sum.inl 0)]
    0

/-- **Transfers of the next-generation splitting.** For infected coordinates `y` as in
`newInfections`, the rates `𝒱 = ((α + ε₁ + μ) E, (δ₁ + μ) I - α γ E, (δ₂ + μ) L - α (1 - γ) E)` of
all other flows of the infected compartments.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eqs. (2) and (4). -/
noncomputable def transfers (p : Params) (y : Fin 1 ⊕ Fin 2 → ℝ) : Fin 1 ⊕ Fin 2 → ℝ :=
  Sum.elim ![(p.α + p.ε₁ + p.μ) * y (Sum.inl 0)]
    ![(p.δ₁ + p.μ) * y (Sum.inr 0) - p.α * p.γ * y (Sum.inl 0),
      (p.δ₂ + p.μ) * y (Sum.inr 1) - p.α * (1 - p.γ) * y (Sum.inl 0)]

/-- **The infected rates split into new infections and transfers.** The `E`, `I` and `L` components
of the vector field are `ℱ - 𝒱`, with `ℱ` taken at the state's `S` and `V`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eqs. (2) and (4). -/
theorem field_infected (p : Params) (x : State) (i : Fin 1 ⊕ Fin 2) :
    field p x (Sum.inl i) = newInfections p S[x] V[x] (fun j => x (Sum.inl j)) i -
      transfers p (fun j => x (Sum.inl j)) i := by
  revert i
  simp only [newInfections, Fin.isValue, transfers, Sum.forall, Sum.elim_inl, cons_val_fin_one,
      Fin.forall_fin_one, field_E, sub_left_inj, add_left_inj, Sum.elim_inr, Pi.zero_apply,
      zero_sub, Fin.forall_fin_two, field_I, cons_val_zero, neg_sub, field_L, cons_val_one,
      and_self, and_true]
  ring

/-- **New-infection matrix.** `F = [[ρ μ, β s, β s], [0, 0, 0], [0, 0, 0]]` in the order
`(E, I, L)`, where `s = S₀ + κ V₀`: only the `E`-row is nonzero.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
noncomputable def ngmF (p : Params) : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  fromBlocks !![p.ρ * p.μ] !![p.β * susceptiblePool p, p.β * susceptiblePool p] 0 0

/-- **Transition matrix.** `V = [[α + ε₁ + μ, 0, 0], [-α γ, δ₁ + μ, 0], [-α (1 - γ), 0, δ₂ + μ]]` in
the order `(E, I, L)`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
noncomputable def ngmV (p : Params) : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  fromBlocks !![p.α + p.ε₁ + p.μ] 0 !![-(p.α * p.γ); -(p.α * (1 - p.γ))]
    (diagonal ![p.δ₁ + p.μ, p.δ₂ + p.μ])

private theorem newInfections_dfe (p : Params) :
    newInfections p (S0 p) (V0 p) = ⇑(LinearMap.toContinuousLinearMap (toLin' (ngmF p))) := by
  funext y i
  revert i
  simp only [newInfections, Fin.isValue, ngmF, susceptiblePool,
      LinearMap.coe_toContinuousLinearMap', toLin'_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two, Sum.forall,
      Sum.elim_inl, cons_val_fin_one, fromBlocks_apply₁₁, of_apply, cons_val', fromBlocks_apply₁₂,
      cons_val_zero, cons_val_one, forall_const, Sum.elim_inr, Pi.zero_apply, fromBlocks_apply₂₁,
      Matrix.zero_apply, zero_mul, fromBlocks_apply₂₂, add_zero, and_true]
  ring

/-- **The new-infection matrix is the derivative of the new infections.** At `S = S₀` and `V = V₀`,
the derivative of `ℱ` at `(E, I, L) = 0` is `F`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem hasFDerivAt_newInfections (p : Params) :
    HasFDerivAt (newInfections p (S0 p) (V0 p))
      (LinearMap.toContinuousLinearMap (toLin' (ngmF p))) 0 := by
  rw [newInfections_dfe]
  exact ContinuousLinearMap.hasFDerivAt _

private theorem transfers_eq (p : Params) :
    transfers p = ⇑(LinearMap.toContinuousLinearMap (toLin' (ngmV p))) := by
  funext y i
  revert i
  simp only [transfers, Fin.isValue, ngmV, LinearMap.coe_toContinuousLinearMap', toLin'_apply,
      mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fin.sum_univ_two, Sum.forall, Sum.elim_inl, cons_val_fin_one,
      fromBlocks_apply₁₁, of_apply, cons_val', fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
      add_zero, implies_true, Sum.elim_inr, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Fin.forall_fin_two, cons_val_zero, neg_mul, diagonal_apply_eq, ne_eq, zero_ne_one,
      not_false_eq_true, diagonal_apply_ne, cons_val_one, one_ne_zero, zero_add, true_and]
  refine ⟨?_, ?_⟩ <;> ring

/-- **The transition matrix is the derivative of the transfers.** The derivative of `𝒱` at
`(E, I, L) = 0` is `V`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem hasFDerivAt_transfers (p : Params) :
    HasFDerivAt (transfers p) (LinearMap.toContinuousLinearMap (toLin' (ngmV p))) 0 := by
  rw [transfers_eq]
  exact ContinuousLinearMap.hasFDerivAt _

/-- **The new-infection matrix is nonnegative.** For admissible parameters every entry of `F` is
nonnegative.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem ngmF_nonneg {p : Params} (hp : p.IsAdmissible) (i j : Fin 1 ⊕ Fin 2) :
    0 ≤ ngmF p i j := by
  have hs : 0 ≤ susceptiblePool p := by
    rw [susceptiblePool_eq]
    have := hp.denom_pos; have := hp.ω_nonneg; have := hp.μ_pos
    have := mul_nonneg hp.κ_nonneg hp.ε_nonneg
    positivity
  have hb := mul_nonneg hp.β_nonneg hs
  have hr := mul_nonneg hp.ρ_nonneg hp.μ_pos.le
  revert i j
  simp only [ngmF, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, fromBlocks_apply₁₁, of_apply,
      cons_val', cons_val_fin_one, fromBlocks_apply₁₂, cons_val_zero, cons_val_one,
      fromBlocks_apply₂₁, Matrix.zero_apply, fromBlocks_apply₂₂, Fin.isValue]
  and_intros <;> first | exact hr | exact hb | exact le_rfl

/-- **The transition matrix is a nonsingular M-matrix.** For admissible parameters `V` is a
nonsingular M-matrix: it is lower triangular with positive diagonal entries `α + ε₁ + μ`, `δ₁ + μ`,
`δ₂ + μ` and nonpositive off-diagonal entries.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem ngmV_isNonsingularMMatrix {p : Params} (hp : p.IsAdmissible) :
    (ngmV p).IsNonsingularMMatrix := by
  have hk : 0 < p.α + p.ε₁ + p.μ := by
    have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; linarith
  have h1 : 0 < p.δ₁ + p.μ := by have := hp.δ₁_nonneg; have := hp.μ_pos; linarith
  have h2 : 0 < p.δ₂ + p.μ := by have := hp.δ₂_nonneg; have := hp.μ_pos; linarith
  have hag := mul_nonneg hp.α_pos.le hp.γ_nonneg
  have hag' := mul_nonneg hp.α_pos.le (sub_nonneg.2 hp.γ_le_one)
  refine ⟨fun i j hij => ?_, ?_⟩
  · revert i j
    simp only [ne_eq, ngmV, Sum.forall, Fin.forall_fin_one, Fin.isValue, Fin.forall_fin_two,
        Sum.inl.injEq, fromBlocks_apply₁₁, of_apply, cons_val', cons_val_fin_one, reduceCtorEq,
        not_false_eq_true, fromBlocks_apply₁₂, Matrix.zero_apply, Std.le_refl, imp_self, and_self,
        and_true, not_true_eq_false, IsEmpty.forall_iff, fromBlocks_apply₂₁, forall_const,
        Sum.inr.injEq, fromBlocks_apply₂₂, cons_val_zero, Left.neg_nonpos_iff, diagonal_apply_eq,
        zero_ne_one, diagonal_apply_ne, cons_val_one, one_ne_zero, true_and]
    exact ⟨hag, hag'⟩
  · have hneg : -ngmV p =
        fromBlocks ((-(p.α + p.ε₁ + p.μ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
          (-!![-(p.α * p.γ); -(p.α * (1 - p.γ))]) (-diagonal ![p.δ₁ + p.μ, p.δ₂ + p.μ]) := by
      rw [ngmV, fromBlocks_neg, neg_zero]
      congr 1
      ext i j
      revert i j
      simp only [Matrix.neg_apply, of_apply, cons_val', cons_val_fin_one, neg_add_rev,
          Matrix.smul_apply, smul_eq_mul, Fin.forall_fin_one, one_apply_eq, mul_one]
    rw [hneg, NextGenerationMatrix.isHurwitz_fromBlocks_zero₁₂_iff]
    refine ⟨isHurwitz_smul_one (by linarith), ?_⟩
    have hdiag := isNonsingularMMatrix_diagonal (e := ![p.δ₁ + p.μ, p.δ₂ + p.μ]) (by
      simp only [Fin.forall_fin_two, Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one]
      exact ⟨h1, h2⟩)
    exact hdiag.2

/-- **Inverse transition matrix.** With `k = α + ε₁ + μ`, in the order `(E, I, L)`, the matrix with
rows `[1 / k, 0, 0]`, `[α γ / (k (δ₁ + μ)), 1 / (δ₁ + μ), 0]` and
`[α (1 - γ) / (k (δ₂ + μ)), 0, 1 / (δ₂ + μ)]`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
noncomputable def ngmVInv (p : Params) : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  fromBlocks !![1 / (p.α + p.ε₁ + p.μ)] 0
    !![p.α * p.γ / ((p.α + p.ε₁ + p.μ) * (p.δ₁ + p.μ));
      p.α * (1 - p.γ) / ((p.α + p.ε₁ + p.μ) * (p.δ₂ + p.μ))]
    (diagonal ![1 / (p.δ₁ + p.μ), 1 / (p.δ₂ + p.μ)])

/-- **The inverse of the transition matrix.** For admissible parameters `V⁻¹ = ngmVInv p`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem ngmV_inv {p : Params} (hp : p.IsAdmissible) : (ngmV p)⁻¹ = ngmVInv p := by
  have hk : p.α + p.ε₁ + p.μ ≠ 0 := by
    have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; positivity
  have h1 : p.δ₁ + p.μ ≠ 0 := by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity
  have h2 : p.δ₂ + p.μ ≠ 0 := by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  revert i j
  simp only [ngmV, ngmVInv, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, Matrix.zero_apply, diagonal_apply_eq,
      diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, Fin.isValue, zero_mul, mul_zero, add_zero, zero_add,
      Matrix.one_apply, ↓reduceIte, and_true, true_and, and_self]
  and_intros
  · field_simp
  · field_simp
    ring
  · field_simp
  · field_simp
    ring
  · field_simp

/-- **The next-generation matrix has rank at most one.** For admissible parameters
`F V⁻¹ = [[R₀, β s / (δ₁ + μ), β s / (δ₂ + μ)], [0, 0, 0], [0, 0, 0]]` with `s = S₀ + κ V₀`: every
row other than the `E`-row vanishes, and its `(E, E)` entry is `R₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem ngm_eq {p : Params} (hp : p.IsAdmissible) :
    ngmF p * (ngmV p)⁻¹ = fromBlocks !![R0 p]
      !![p.β * susceptiblePool p / (p.δ₁ + p.μ), p.β * susceptiblePool p / (p.δ₂ + p.μ)] 0 0 := by
  have hk : p.α + p.ε₁ + p.μ ≠ 0 := by
    have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; positivity
  have h1 : p.δ₁ + p.μ ≠ 0 := by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity
  have h2 : p.δ₂ + p.μ ≠ 0 := by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity
  rw [ngmV_inv hp, R0_eq hp]
  ext i j
  revert i j
  simp only [ngmF, ngmVInv, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, Matrix.zero_apply, diagonal_apply_eq,
      diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Fin.isValue, zero_mul,
      mul_zero, add_zero, zero_add, and_true, and_self]
  and_intros
  · field_simp
  · field_simp
  · field_simp

/-- **The basic reproduction number is nonnegative.** For admissible parameters `0 ≤ R₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem R0_nonneg {p : Params} (hp : p.IsAdmissible) : 0 ≤ R0 p := by
  have hk : 0 < p.α + p.ε₁ + p.μ := by
    have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; linarith
  have h1 : 0 < p.δ₁ + p.μ := by have := hp.δ₁_nonneg; have := hp.μ_pos; linarith
  have h2 : 0 < p.δ₂ + p.μ := by have := hp.δ₂_nonneg; have := hp.μ_pos; linarith
  have hn : 0 ≤ p.ω + p.μ + p.κ * p.ε := by
    have := mul_nonneg hp.κ_nonneg hp.ε_nonneg; have := hp.ω_nonneg; have := hp.μ_pos; linarith
  have hd := hp.denom_pos
  have hba := mul_nonneg hp.β_nonneg hp.α_pos.le
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact div_nonneg (mul_nonneg hp.ρ_nonneg hp.μ_pos.le) hk.le
  · exact div_nonneg (mul_nonneg (mul_nonneg hba hp.γ_nonneg) hn) (by positivity)
  · exact div_nonneg (mul_nonneg (mul_nonneg hba (sub_nonneg.2 hp.γ_le_one)) hn) (by positivity)

private theorem spectrum_fromBlocks_row (r : ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ) :
    spectrum ℂ ((fromBlocks !![r] B (0 : Matrix (Fin 2) (Fin 1) ℝ) 0).map (algebraMap ℝ ℂ)) =
      {(r : ℂ), 0} := by
  rw [← Matrix.spectrum_transpose, ← Matrix.transpose_map, fromBlocks_transpose, transpose_zero,
    transpose_zero]
  have h1 : (!![r]ᵀ : Matrix (Fin 1) (Fin 1) ℝ) = r • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  have h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) = (0 : ℝ) • 1 := by simp
  ext μ
  rw [NextGenerationMatrix.mem_spectrum_fromBlocks_zero₁₂, h1, Matrix.spectrum_smul_one, h0,
    Matrix.spectrum_smul_one]
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff, Complex.ofReal_zero]

/-- **The basic reproduction number is the spectral radius of the next-generation matrix.** For
admissible parameters `ρ(F V⁻¹) = R_E + R_I + R_L` (`NextGenerationMatrix.R0`).

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem R0_eq_ngm {p : Params} (hp : p.IsAdmissible) :
    NextGenerationMatrix.R0 (ngmF p) (ngmV p) = R0 p := by
  rw [NextGenerationMatrix.R0, ngm_eq hp, spectralRadius, quasispectrum_eq_spectrum_union_zero,
    spectrum_fromBlocks_row, Set.union_singleton, Set.insert_eq_of_mem (by simp), iSup_insert,
    iSup_singleton]
  simp [abs_of_nonneg (R0_nonneg hp)]

/-- **Coupling block of the Jacobian at the disease-free equilibrium.** The derivatives of the `S`
and `V` rates with respect to `(E, I, L)` at `P₀`: `[[-ρ μ, -β S₀, -β S₀], [ε₁, -κ β V₀, -κ β V₀]]`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Appendix B, the matrix J(P₀). -/
noncomputable def dfeCoupling (p : Params) : Matrix (Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  fromCols !![-(p.ρ * p.μ); p.ε₁]
    !![-(p.β * S0 p), -(p.β * S0 p); -(p.κ * p.β * V0 p), -(p.κ * p.β * V0 p)]

/-- **Uninfected block of the Jacobian at the disease-free equilibrium.**
`D = [[-(ε + μ), ω], [ε, -(ω + μ)]]`, the derivative of the `S` and `V` rates with respect to
`(S, V)` at `P₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Appendix B, the matrix J(P₀). -/
def dfeUninfected (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(p.ε + p.μ), p.ω; p.ε, -(p.ω + p.μ)]

/-- **Jacobian at the disease-free equilibrium.** The block lower-triangular matrix
`[[F - V, 0], [C, D]]` in the order `(E, I, L; S, V)`, with `C = dfeCoupling p` and
`D = dfeUninfected p`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Appendix B, the matrix J(P₀). -/
noncomputable def dfeJacobian (p : Params) :
    Matrix ((Fin 1 ⊕ Fin 2) ⊕ Fin 2) ((Fin 1 ⊕ Fin 2) ⊕ Fin 2) ℝ :=
  fromBlocks (ngmF p - ngmV p) 0 (dfeCoupling p) (dfeUninfected p)

/-- **Derivative of the vector field at the disease-free equilibrium.** The vector field has
derivative `dfeJacobian p` at `P₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Appendix B, the matrix J(P₀). -/
theorem hasFDerivAt_field_dfe (p : Params) :
    HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (toLin' (dfeJacobian p))) (dfe p) := by
  rw [hasFDerivAt_pi']
  have hE := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl (Sum.inl 0) : (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (dfe p)
  have hI := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl (Sum.inr 0) : (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (dfe p)
  have hL := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl (Sum.inr 1) : (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (dfe p)
  have hS := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr 0 : (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (dfe p)
  have hV := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr 1 : (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (dfe p)
  simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have h := ((((hS.const_mul p.β).mul (hI.add hL)).add
      ((hV.const_mul (p.κ * p.β)).mul (hI.add hL))).add (hE.const_mul (p.ρ * p.μ))).sub
      (hE.const_mul (p.α + p.ε₁ + p.μ))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => field_E p z)
    ext v
    simp only [dfe, Fin.isValue, Sum.elim_inr, cons_val_zero, smul_add, Pi.add_apply, Sum.elim_inl,
        Pi.zero_apply, add_zero, zero_smul, cons_val_one, cons_val_fin_one, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dfeJacobian, ngmF, susceptiblePool,
        ngmV, dfeCoupling, dfeUninfected, neg_add_rev, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', toLin'_apply, mulVec, dotProduct,
        Fintype.sum_sum_type, fromBlocks_apply₁₁, Matrix.sub_apply, Finset.univ_unique,
        Fin.default_eq_zero, of_apply, cons_val', Finset.sum_singleton, fromBlocks_apply₁₂,
        Matrix.zero_apply, sub_zero, Fin.sum_univ_two, zero_mul, Finset.sum_const_zero]
    ring
  · have h := (hE.const_mul (p.α * p.γ)).sub (hI.const_mul (p.δ₁ + p.μ))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => field_I p z)
    ext v
    simp only [Fin.isValue, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        dfeJacobian, ngmF, ngmV, dfeCoupling, dfeUninfected, neg_add_rev,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', toLin'_apply, mulVec,
        dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, Matrix.sub_apply, Finset.univ_unique,
        Fin.default_eq_zero, fromBlocks_apply₂₁, Matrix.zero_apply, of_apply, cons_val',
        cons_val_fin_one, cons_val_zero, sub_neg_eq_add, zero_add, Finset.sum_singleton,
        fromBlocks_apply₂₂, zero_sub, neg_mul, Finset.sum_neg_distrib, Fin.sum_univ_two,
        diagonal_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, diagonal_apply_ne, zero_mul,
        add_zero, fromBlocks_apply₁₂, Finset.sum_const_zero]
    ring
  · have h := (hE.const_mul (p.α * (1 - p.γ))).sub (hL.const_mul (p.δ₂ + p.μ))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => field_L p z)
    ext v
    simp only [Fin.isValue, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        dfeJacobian, ngmF, ngmV, dfeCoupling, dfeUninfected, neg_add_rev,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', toLin'_apply, mulVec,
        dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, Matrix.sub_apply, Finset.univ_unique,
        Fin.default_eq_zero, fromBlocks_apply₂₁, Matrix.zero_apply, of_apply, cons_val',
        cons_val_fin_one, cons_val_one, sub_neg_eq_add, zero_add, Finset.sum_singleton,
        fromBlocks_apply₂₂, zero_sub, neg_mul, Finset.sum_neg_distrib, Fin.sum_univ_two, ne_eq,
        one_ne_zero, not_false_eq_true, diagonal_apply_ne, zero_mul, diagonal_apply_eq,
        fromBlocks_apply₁₂, Finset.sum_const_zero, add_zero]
    ring
  · have h := (((((hasFDerivAt_const p.μ (dfe p)).sub (hE.const_mul (p.ρ * p.μ))).sub
      ((hS.const_mul p.β).mul (hI.add hL))).add (hV.const_mul p.ω)).sub
      (hS.const_mul (p.ε + p.μ)))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => field_S p z)
    ext v
    simp only [Fin.isValue, zero_sub, dfe, Sum.elim_inr, cons_val_zero, smul_add, Pi.add_apply,
        Sum.elim_inl, Pi.zero_apply, add_zero, zero_smul, sub_apply, add_apply, neg_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dfeJacobian, ngmF, ngmV,
        dfeCoupling, dfeUninfected, neg_add_rev, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', toLin'_apply, mulVec, dotProduct,
        Fintype.sum_sum_type, fromBlocks_apply₂₁, Finset.univ_unique, Fin.default_eq_zero,
        fromCols_apply_inl, of_apply, cons_val', cons_val_fin_one, neg_mul, Finset.sum_neg_distrib,
        Finset.sum_singleton, fromCols_apply_inr, Fin.sum_univ_two, cons_val_one,
        fromBlocks_apply₂₂]
    ring
  · have h := ((((hS.const_mul p.ε).add (hE.const_mul p.ε₁)).sub (hV.const_mul p.ω)).sub
      ((hV.const_mul (p.κ * p.β)).mul (hI.add hL))).sub (hV.const_mul p.μ)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => field_V p z)
    ext v
    simp only [Fin.isValue, dfe, Sum.elim_inr, cons_val_one, cons_val_fin_one, smul_add,
        Pi.add_apply, Sum.elim_inl, Pi.zero_apply, add_zero, zero_smul, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dfeJacobian, ngmF, ngmV,
        dfeCoupling, dfeUninfected, neg_add_rev, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', toLin'_apply, mulVec, dotProduct,
        Fintype.sum_sum_type, fromBlocks_apply₂₁, Finset.univ_unique, Fin.default_eq_zero,
        fromCols_apply_inl, of_apply, cons_val', Finset.sum_singleton, fromCols_apply_inr,
        Fin.sum_univ_two, cons_val_zero, neg_mul, fromBlocks_apply₂₂]
    ring

/-- **The uninfected block is Hurwitz.** For admissible parameters both eigenvalues of `D` have
negative real part: its trace is `-(ε + ω + 2 μ) < 0` and its determinant is `μ (ε + ω + μ) > 0`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Appendix B, proof of Theorem
1. -/
theorem dfeUninfected_isHurwitz {p : Params} (hp : p.IsAdmissible) :
    (dfeUninfected p).IsHurwitz := by
  rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
  simp only [dfeUninfected, neg_add_rev, trace_fin_two, Fin.isValue, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_val_one, det_fin_two, sub_pos]
  have := hp.ε_nonneg; have := hp.ω_nonneg; have := hp.μ_pos
  constructor <;> nlinarith

/-- **Linearized threshold at the disease-free equilibrium.** For admissible parameters every
eigenvalue of the Jacobian at `P₀` has negative real part if and only if `R₀ < 1`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 1 and
Appendix B. -/
theorem isHurwitz_dfeJacobian_iff {p : Params} (hp : p.IsAdmissible) :
    (dfeJacobian p).IsHurwitz ↔ R0 p < 1 := by
  rw [dfeJacobian, NextGenerationMatrix.isHurwitz_fromBlocks_zero₁₂_iff,
    NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one (ngmF_nonneg hp)
      (ngmV_isNonsingularMMatrix hp), R0_eq_ngm hp]
  exact and_iff_left (dfeUninfected_isHurwitz hp)

/-- **Linearized instability of the disease-free equilibrium.** For admissible parameters with
`R₀ > 1` the Jacobian at `P₀` has an eigenvalue with positive real part.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 1 and
Appendix B. -/
theorem exists_re_pos_dfeJacobian {p : Params} (hp : p.IsAdmissible) (h : 1 < R0 p) :
    ∃ μ ∈ spectrum ℂ ((dfeJacobian p).map (algebraMap ℝ ℂ)), 0 < μ.re :=
  NextGenerationMatrix.exists_re_pos_jacobian_of_one_lt_R0 _ _ (ngmF_nonneg hp)
    (ngmV_isNonsingularMMatrix hp) (by rwa [R0_eq_ngm hp])

/-- **Theorem 1, local exponential stability of the disease-free equilibrium.** For admissible
parameters with `R₀ < 1` there are `δ, K, a > 0` such that every forward solution with
`‖x 0 - P₀‖ < δ` satisfies `‖x t - P₀‖ ≤ K e^{-a t} ‖x 0 - P₀‖` for all `t ≥ 0`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 1 and
Appendix B. -/
theorem dfe_decay_of_R0_lt_one {p : Params} (hp : p.IsAdmissible) (h : R0 p < 1) :
    ∃ δ K a : ℝ, 0 < δ ∧ 0 < K ∧ 0 < a ∧ ∀ x : ℝ → State, IsSolution p x →
      ‖x 0 - dfe p‖ < δ → ∀ t, 0 ≤ t → ‖x t - dfe p‖ ≤ K * Real.exp (-(a * t)) * ‖x 0 - dfe p‖ :=
  NextGenerationMatrix.globalSolution_decay_of_R0_lt_one (field_dfe hp) (hasFDerivAt_field_dfe p)
    (ngmF_nonneg hp) (ngmV_isNonsingularMMatrix hp) (dfeUninfected_isHurwitz hp)
    (by rwa [R0_eq_ngm hp])

/-- **Vertical transmission alone cannot sustain the infection.** For admissible parameters
`R_E < 1`, since `ρ μ ≤ μ < α + ε₁ + μ`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4). -/
theorem RE_lt_one {p : Params} (hp : p.IsAdmissible) : RE p < 1 := by
  have hk : 0 < p.α + p.ε₁ + p.μ := by
    have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; linarith
  rw [RE, div_lt_one hk]
  have := hp.α_pos; have := hp.ε₁_nonneg
  nlinarith [hp.ρ_le_one, hp.μ_pos]

/-- **Vaccinating susceptibles shrinks the effective susceptible pool.** For admissible parameters
with `κ < 1`, the pool `S₀ + κ V₀` is strictly decreasing in the vaccination rate `ε` on `[0, ∞)`,
the other parameters being fixed.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4), and Section
5, Table 2. -/
theorem susceptiblePool_strictAntiOn {p : Params} (hp : p.IsAdmissible) (hκ : p.κ < 1) :
    StrictAntiOn (fun e => susceptiblePool { p with ε := e }) (Ici 0) := by
  intro e he e' he' hee'
  simp only [susceptiblePool_eq]
  have := hp.ω_nonneg; have := hp.μ_pos
  have he0 : (0 : ℝ) ≤ e := he
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (sub_pos.2 hκ) (sub_pos.2 hee'), mul_pos (sub_pos.2 hκ) (sub_pos.2 hee')]

/-- **Vaccinating susceptibles lowers the basic reproduction number.** For admissible parameters
with `κ < 1` and `β > 0`, `R₀` is strictly decreasing in the vaccination rate `ε` on `[0, ∞)`, the
other parameters being fixed.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Eq. (4), and Section
5, Table 2. -/
theorem R0_strictAntiOn {p : Params} (hp : p.IsAdmissible) (hκ : p.κ < 1) (hβ : 0 < p.β) :
    StrictAntiOn (fun e => R0 { p with ε := e }) (Ici 0) := by
  intro e he e' he' hee'
  have hpe : ({ p with ε := e } : Params).IsAdmissible := { hp with ε_nonneg := he }
  have hpe' : ({ p with ε := e' } : Params).IsAdmissible := { hp with ε_nonneg := he' }
  have hs := susceptiblePool_strictAntiOn hp hκ he he' hee'
  simp only at hs
  simp only [R0_eq hpe, R0_eq hpe']
  have hk : 0 < p.α + p.ε₁ + p.μ := by
    have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; linarith
  have h1 : 0 < p.δ₁ + p.μ := by have := hp.δ₁_nonneg; have := hp.μ_pos; linarith
  have h2 : 0 < p.δ₂ + p.μ := by have := hp.δ₂_nonneg; have := hp.μ_pos; linarith
  have hθ : 0 < p.γ / (p.δ₁ + p.μ) + (1 - p.γ) / (p.δ₂ + p.μ) := by
    rcases hp.γ_nonneg.lt_or_eq with hγ | hγ
    · exact add_pos_of_pos_of_nonneg (div_pos hγ h1) (div_nonneg (sub_nonneg.2 hp.γ_le_one) h2.le)
    · rw [← hγ]; simp only [zero_div, sub_zero, zero_add]; exact div_pos one_pos h2
  rw [div_lt_div_iff_of_pos_right hk]
  have := mul_pos (mul_pos hβ hp.α_pos) hθ
  nlinarith

-- Weight `γ (δ₂ + μ) + (1 - γ) (δ₁ + μ)` of the infectious stages.
private noncomputable def stageWeight (p : Params) : ℝ :=
  p.γ * (p.δ₂ + p.μ) + (1 - p.γ) * (p.δ₁ + p.μ)

private theorem stageWeight_pos {p : Params} (hp : p.IsAdmissible) : 0 < stageWeight p := by
  have := hp.δ₁_nonneg; have := hp.δ₂_nonneg; have := hp.μ_pos; have := hp.γ_nonneg
  have := hp.γ_le_one
  unfold stageWeight
  nlinarith

private theorem R0_eq_stageWeight {p : Params} (hp : p.IsAdmissible) :
    R0 p * ((p.α + p.ε₁ + p.μ) * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ))) =
      p.ρ * p.μ * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) +
        p.β * susceptiblePool p * p.α * stageWeight p := by
  have hk : p.α + p.ε₁ + p.μ ≠ 0 := by
    have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; positivity
  have h1 : p.δ₁ + p.μ ≠ 0 := by have := hp.δ₁_nonneg; have := hp.μ_pos; positivity
  have h2 : p.δ₂ + p.μ ≠ 0 := by have := hp.δ₂_nonneg; have := hp.μ_pos; positivity
  rw [R0_eq hp, stageWeight]
  field_simp

-- The relations satisfied by an equilibrium with `E > 0`.
private theorem endemic_rel {p : Params} {x : State} (hf : field p x = 0) (hE : 0 < E[x]) :
    (p.δ₁ + p.μ) * I[x] = p.α * p.γ * E[x] ∧ (p.δ₂ + p.μ) * L[x] = p.α * (1 - p.γ) * E[x] ∧
    p.β * (S[x] + p.κ * V[x]) * p.α * stageWeight p =
      (p.α + p.ε₁ + p.μ - p.ρ * p.μ) * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) ∧
    p.μ * (S[x] + V[x]) + (p.α + p.μ) * E[x] = p.μ ∧
    p.ε * S[x] + p.ε₁ * E[x] - (p.ω + p.μ) * V[x] - p.κ * p.β * V[x] * (I[x] + L[x]) = 0 := by
  have eE := congrFun hf (Sum.inl (Sum.inl 0))
  have eI := congrFun hf (Sum.inl (Sum.inr 0))
  have eL := congrFun hf (Sum.inl (Sum.inr 1))
  have eS := congrFun hf (Sum.inr 0)
  have eV := congrFun hf (Sum.inr 1)
  simp only [field_E, field_I, field_L, field_S, field_V, Pi.zero_apply] at eE eI eL eS eV
  refine ⟨by linear_combination -eI, by linear_combination -eL, ?_,
    by linear_combination -eS - eV - eE, by linear_combination eV⟩
  have h : (p.β * (S[x] + p.κ * V[x]) * p.α * stageWeight p -
      (p.α + p.ε₁ + p.μ - p.ρ * p.μ) * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ))) * E[x] = 0 := by
    unfold stageWeight
    linear_combination ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) * eE +
      (p.β * (S[x] + p.κ * V[x]) * (p.δ₂ + p.μ)) * eI +
      (p.β * (S[x] + p.κ * V[x]) * (p.δ₁ + p.μ)) * eL
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · exact absurd h hE.ne'

-- At an endemic equilibrium the effective susceptible pool is below its disease-free value.
private theorem pool_lt_of_endemic {p : Params} (hp : p.IsAdmissible) {x : State}
    (hx : x ∈ feasible) (hf : field p x = 0) (hE : 0 < E[x]) :
    S[x] + p.κ * V[x] < susceptiblePool p := by
  obtain ⟨hx0, -⟩ := hx
  obtain ⟨-, -, -, h4, h5⟩ := endemic_rel hf hE
  have hS := hx0 (Sum.inr 0); have hV := hx0 (Sum.inr 1)
  have hJ : 0 ≤ I[x] + L[x] := add_nonneg (hx0 (Sum.inl (Sum.inr 0))) (hx0 (Sum.inl (Sum.inr 1)))
  have eE := congrFun hf (Sum.inl (Sum.inl 0))
  simp only [field_E, Pi.zero_apply] at eE
  have hμ := hp.μ_pos; have hα := hp.α_pos
  have hP : p.μ ≤ p.ω + p.μ + p.κ * p.ε := by
    have := mul_nonneg hp.κ_nonneg hp.ε_nonneg; have := hp.ω_nonneg; linarith
  have hZ : 0 < (p.α + p.μ) * E[x] := mul_pos (add_pos hα hμ) hE
  set X := p.κ * p.β * V[x] * (I[x] + L[x]) with hXdef
  -- `X - ε₁ E ≤ (α + μ - ρ μ) E`, since `X = (α + ε₁ + μ - ρ μ) E - β S J`
  have hX : X - p.ε₁ * E[x] ≤ (p.α + p.μ - p.ρ * p.μ) * E[x] := by
    have hid : X - p.ε₁ * E[x] - (p.α + p.μ - p.ρ * p.μ) * E[x] =
        -(p.β * S[x] * (I[x] + L[x])) := by linear_combination eE
    have : 0 ≤ p.β * S[x] * (I[x] + L[x]) := mul_nonneg (mul_nonneg hp.β_nonneg hS) hJ
    linarith
  have hmain : p.μ * (1 - p.κ) * (X - p.ε₁ * E[x]) <
      (p.ω + p.μ + p.κ * p.ε) * ((p.α + p.μ) * E[x]) := by
    have h4' : p.μ * ((p.α + p.μ) * E[x]) ≤ (p.ω + p.μ + p.κ * p.ε) * ((p.α + p.μ) * E[x]) :=
      mul_le_mul_of_nonneg_right hP hZ.le
    rcases hp.κ_nonneg.lt_or_eq with hκ | hκ
    · have hc : 0 ≤ p.μ * (1 - p.κ) := mul_nonneg hμ.le (sub_nonneg.2 hp.κ_le_one)
      have t1 := mul_le_mul_of_nonneg_left hX hc
      have hρE : 0 ≤ p.ρ * p.μ * E[x] := mul_nonneg (mul_nonneg hp.ρ_nonneg hμ.le) hE.le
      have t2 : p.μ * (1 - p.κ) * ((p.α + p.μ - p.ρ * p.μ) * E[x]) ≤
          p.μ * (1 - p.κ) * ((p.α + p.μ) * E[x]) := by
        apply mul_le_mul_of_nonneg_left _ hc
        linarith
      have t3 : p.μ * (1 - p.κ) * ((p.α + p.μ) * E[x]) < p.μ * ((p.α + p.μ) * E[x]) := by
        have := mul_pos hκ (mul_pos hμ hZ)
        linarith
      linarith
    · have hX0 : X = 0 := by rw [hXdef, ← hκ]; ring
      have e : p.μ * (1 - p.κ) * (X - p.ε₁ * E[x]) = -(p.μ * (p.ε₁ * E[x])) := by
        rw [hX0, ← hκ]; ring
      have := mul_nonneg hμ.le (mul_nonneg hp.ε₁_nonneg hE.le)
      have := lt_of_lt_of_le (mul_pos hμ hZ) h4'
      linarith
  have key : p.μ * ((S[x] + p.κ * V[x]) * (p.ε + p.ω + p.μ) - (p.ω + p.μ + p.κ * p.ε)) =
      p.μ * (1 - p.κ) * (X - p.ε₁ * E[x]) -
        (p.ω + p.μ + p.κ * p.ε) * ((p.α + p.μ) * E[x]) := by
    linear_combination (p.ω + p.μ + p.κ * p.ε) * h4 + (p.μ * (1 - p.κ)) * h5
  have hneg : p.μ * ((S[x] + p.κ * V[x]) * (p.ε + p.ω + p.μ) - (p.ω + p.μ + p.κ * p.ε)) < 0 := by
    rw [key]; linarith
  have := neg_of_mul_neg_right hneg hμ.le
  rw [susceptiblePool_eq, lt_div_iff₀ hp.denom_pos]
  linarith

/-- **An endemic equilibrium forces the basic reproduction number above one.** For admissible
parameters, an equilibrium in `Ω` with `E > 0` has `R₀ > 1`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Proposition 1 and
Appendix A. -/
theorem one_lt_R0_of_endemic {p : Params} (hp : p.IsAdmissible) {x : State}
    (hx : x ∈ feasible) (hf : field p x = 0) (hE : 0 < E[x]) : 1 < R0 p := by
  have hlt := pool_lt_of_endemic hp hx hf hE
  obtain ⟨-, -, h3, -, -⟩ := endemic_rel hf hE
  have hw := stageWeight_pos hp
  have hk : 0 < p.α + p.ε₁ + p.μ := by
    have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; linarith
  have h1 : 0 < p.δ₁ + p.μ := by have := hp.δ₁_nonneg; have := hp.μ_pos; linarith
  have h2 : 0 < p.δ₂ + p.μ := by have := hp.δ₂_nonneg; have := hp.μ_pos; linarith
  have ha := mul_pos h1 h2
  have hR := R0_eq_stageWeight hp
  have hρμ : p.ρ * p.μ < p.α + p.ε₁ + p.μ := by
    have := hp.α_pos; have := hp.ε₁_nonneg; nlinarith [hp.ρ_le_one, hp.μ_pos]
  -- `β α w > 0`
  have hbw : 0 < p.β * p.α * stageWeight p := by
    rcases (mul_nonneg (mul_nonneg hp.β_nonneg hp.α_pos.le) hw.le).lt_or_eq with h | h
    · exact h
    · have e : p.β * (S[x] + p.κ * V[x]) * p.α * stageWeight p =
          (S[x] + p.κ * V[x]) * (p.β * p.α * stageWeight p) := by ring
      rw [e, ← h, mul_zero] at h3
      nlinarith [mul_pos (sub_pos.2 hρμ) ha]
  by_contra hle
  push Not at hle
  have : R0 p * ((p.α + p.ε₁ + p.μ) * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ))) ≤
      (p.α + p.ε₁ + p.μ) * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) :=
    mul_le_of_le_one_left (by positivity) hle
  nlinarith [mul_lt_mul_of_pos_left hlt hbw]

/-- **Below threshold the disease-free equilibrium is the only feasible equilibrium.** For
admissible parameters with `R₀ ≤ 1`, every equilibrium in `Ω` equals `P₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Proposition 1 and
Appendix A. -/
theorem eq_dfe_of_R0_le_one {p : Params} (hp : p.IsAdmissible) (hR : R0 p ≤ 1) {x : State}
    (hx : x ∈ feasible) (hf : field p x = 0) : x = dfe p := by
  refine eq_dfe_of_field_eq_zero hp hf ?_
  rcases (hx.1 (Sum.inl (Sum.inl 0))).lt_or_eq with h | h
  · exact absurd (one_lt_R0_of_endemic hp hx hf h) (not_lt.2 hR)
  · exact h.symm

-- The value `S + κ V` of the effective susceptible pool at an endemic equilibrium.
private noncomputable def poolStar (p : Params) : ℝ :=
  (p.α + p.ε₁ + p.μ - p.ρ * p.μ) * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) / (p.β * p.α * stageWeight p)

-- `E` on the endemic line `S + κ V = poolStar`, `μ (S + V) + (α + μ) E = μ`, at `V = v`.
private noncomputable def lineE (p : Params) (v : ℝ) : ℝ :=
  p.μ * (1 - poolStar p - (1 - p.κ) * v) / (p.α + p.μ)

-- The point of the endemic line with `V = v`.
private noncomputable def linePoint (p : Params) (v : ℝ) : State :=
  Sum.elim (Sum.elim ![lineE p v]
      ![p.α * p.γ * lineE p v / (p.δ₁ + p.μ), p.α * (1 - p.γ) * lineE p v / (p.δ₂ + p.μ)])
    ![poolStar p - p.κ * v, v]

-- The `V`-equation along the endemic line.
private noncomputable def linePsi (p : Params) (v : ℝ) : ℝ :=
  p.ε * (poolStar p - p.κ * v) + p.ε₁ * lineE p v - (p.ω + p.μ) * v -
    p.κ * p.β * v * (p.α * stageWeight p / ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) * lineE p v)

private theorem stage_pos {p : Params} (hp : p.IsAdmissible) :
    0 < p.α + p.ε₁ + p.μ ∧ 0 < p.δ₁ + p.μ ∧ 0 < p.δ₂ + p.μ ∧ p.ρ * p.μ < p.α + p.ε₁ + p.μ := by
  have := hp.α_pos; have := hp.ε₁_nonneg; have := hp.μ_pos; have := hp.δ₁_nonneg
  have := hp.δ₂_nonneg
  refine ⟨by linarith, by linarith, by linarith, by nlinarith [hp.ρ_le_one]⟩

-- For `R₀ > 1`: `β α w > 0` and `0 < poolStar < susceptiblePool`.
private theorem poolStar_bounds {p : Params} (hp : p.IsAdmissible) (h : 1 < R0 p) :
    0 < p.β * p.α * stageWeight p ∧ 0 < poolStar p ∧ poolStar p < susceptiblePool p := by
  obtain ⟨hk, h1, h2, hρμ⟩ := stage_pos hp
  have ha := mul_pos h1 h2
  have hR := R0_eq_stageWeight hp
  have hgt : (p.α + p.ε₁ + p.μ) * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) <
      R0 p * ((p.α + p.ε₁ + p.μ) * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ))) :=
    lt_mul_of_one_lt_left (mul_pos hk ha) h
  have hnum : 0 < (p.α + p.ε₁ + p.μ - p.ρ * p.μ) * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) :=
    mul_pos (sub_pos.2 hρμ) ha
  have hs : 0 ≤ susceptiblePool p := by
    rw [susceptiblePool_eq]
    have := hp.denom_pos; have := hp.ω_nonneg; have := hp.μ_pos
    have := mul_nonneg hp.κ_nonneg hp.ε_nonneg
    positivity
  have hbig : (p.α + p.ε₁ + p.μ - p.ρ * p.μ) * ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) <
      susceptiblePool p * (p.β * p.α * stageWeight p) := by nlinarith
  have hbw : 0 < p.β * p.α * stageWeight p := by
    rcases (mul_nonneg (mul_nonneg hp.β_nonneg hp.α_pos.le) (stageWeight_pos hp).le).lt_or_eq
      with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hbig; linarith
  refine ⟨hbw, div_pos hnum hbw, ?_⟩
  rw [poolStar, div_lt_iff₀ hbw]
  exact hbig

private theorem pool_le_one {p : Params} (hp : p.IsAdmissible) : susceptiblePool p ≤ 1 := by
  rw [susceptiblePool_eq, div_le_one hp.denom_pos]
  nlinarith [hp.κ_le_one, hp.ε_nonneg]

-- Points of the endemic line with `V = v ≥ 0`, `E > 0` and `linePsi = 0` are endemic equilibria in
-- the feasible region.
private theorem linePoint_spec {p : Params} (hp : p.IsAdmissible) (h : 1 < R0 p) {v : ℝ}
    (hv : 0 ≤ v) (hE : 0 < lineE p v) (hψ : linePsi p v = 0) :
    linePoint p v ∈ feasible ∧ field p (linePoint p v) = 0 ∧ 0 < E[linePoint p v] := by
  obtain ⟨hk, h1, h2, -⟩ := stage_pos hp
  obtain ⟨hbw, hσ, -⟩ := poolStar_bounds hp h
  have hμ := hp.μ_pos; have hα := hp.α_pos
  have hw := stageWeight_pos hp
  have hlE : p.μ * (poolStar p - p.κ * v + v) + (p.α + p.μ) * lineE p v = p.μ := by
    simp only [lineE]
    field_simp
    ring
  have hβ : 0 < p.β := by
    by_contra hb
    push Not at hb
    have : p.β * p.α * stageWeight p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hb hα.le) hw.le
    linarith
  have hJ : p.α * p.γ * lineE p v / (p.δ₁ + p.μ) + p.α * (1 - p.γ) * lineE p v / (p.δ₂ + p.μ) =
      p.α * stageWeight p * lineE p v / ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) := by
    unfold stageWeight
    field_simp
  have hfE : field p (linePoint p v) (Sum.inl (Sum.inl 0)) = 0 := by
    simp only [field_E, linePoint, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    rw [hJ, poolStar]
    field_simp
    ring
  have hfI : field p (linePoint p v) (Sum.inl (Sum.inr 0)) = 0 := by
    simp only [field_I, linePoint, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Fin.isValue]
    field_simp
    ring
  have hfL : field p (linePoint p v) (Sum.inl (Sum.inr 1)) = 0 := by
    simp only [field_L, linePoint, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue]
    field_simp
    ring
  have hfV : field p (linePoint p v) (Sum.inr 1) = 0 := by
    rw [← hψ]
    simp only [field_V, linePsi, linePoint, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    rw [hJ]
    ring
  have hfS : field p (linePoint p v) (Sum.inr 0) = 0 := by
    have hsum : field p (linePoint p v) (Sum.inr 0) = p.μ - p.μ * (poolStar p - p.κ * v + v) -
        (p.α + p.μ) * lineE p v - field p (linePoint p v) (Sum.inr 1) -
        field p (linePoint p v) (Sum.inl (Sum.inl 0)) := by
      simp only [field_E, field_S, field_V, linePoint, Sum.elim_inl, Sum.elim_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      ring
    rw [hsum, hfV, hfE]
    linarith
  have hf : field p (linePoint p v) = 0 :=
    state_ext (by simpa using hfE) (by simpa using hfI) (by simpa using hfL) (by simpa using hfS)
      (by simpa using hfV)
  have hE1 : lineE p v < 1 := by
    rw [lineE, div_lt_one (add_pos hα hμ)]
    have : 0 ≤ (1 - p.κ) * v := mul_nonneg (sub_nonneg.2 hp.κ_le_one) hv
    nlinarith
  have hJ0 : 0 ≤ p.α * p.γ * lineE p v / (p.δ₁ + p.μ) +
      p.α * (1 - p.γ) * lineE p v / (p.δ₂ + p.μ) :=
    add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hα.le hp.γ_nonneg) hE.le) h1.le)
      (div_nonneg (mul_nonneg (mul_nonneg hα.le (sub_nonneg.2 hp.γ_le_one)) hE.le) h2.le)
  have hS : 0 < poolStar p - p.κ * v := by
    have e := hfS
    simp only [field_S, linePoint, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at e
    by_contra hS
    push Not at hS
    have t1 : 0 ≤ -(p.β * (poolStar p - p.κ * v) * (p.α * p.γ * lineE p v / (p.δ₁ + p.μ) +
        p.α * (1 - p.γ) * lineE p v / (p.δ₂ + p.μ))) := by
      rw [neg_nonneg]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.β_nonneg hS) hJ0
    have t2 : 0 ≤ -((p.ε + p.μ) * (poolStar p - p.κ * v)) := by
      rw [neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hp.ε_nonneg]) hS
    have t3 : p.ρ * p.μ * lineE p v < p.μ := by
      have : p.ρ * lineE p v < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left hE.le hp.ρ_le_one) hE1
      nlinarith
    have t4 := mul_nonneg hp.ω_nonneg hv
    linarith
  refine ⟨⟨?_, ?_⟩, hf, hE⟩
  · simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, linePoint, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    refine ⟨⟨hE.le, ?_, ?_⟩, hS.le, hv⟩
    · exact div_nonneg (mul_nonneg (mul_nonneg hα.le hp.γ_nonneg) hE.le) h1.le
    · exact div_nonneg (mul_nonneg (mul_nonneg hα.le (sub_nonneg.2 hp.γ_le_one)) hE.le) h2.le
  · rw [sum_state]
    simp only [linePoint, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue]
    have tI : p.μ * (p.α * p.γ * lineE p v / (p.δ₁ + p.μ)) ≤ p.α * p.γ * lineE p v := by
      rw [mul_div_assoc', div_le_iff₀ h1]
      have := mul_nonneg (mul_nonneg hα.le hp.γ_nonneg) hE.le
      nlinarith [hp.δ₁_nonneg]
    have tL : p.μ * (p.α * (1 - p.γ) * lineE p v / (p.δ₂ + p.μ)) ≤ p.α * (1 - p.γ) * lineE p v := by
      rw [mul_div_assoc', div_le_iff₀ h2]
      have := mul_nonneg (mul_nonneg hα.le (sub_nonneg.2 hp.γ_le_one)) hE.le
      nlinarith [hp.δ₂_nonneg]
    refine le_of_mul_le_mul_left ?_ hμ
    nlinarith

private theorem linePsi_eq (p : Params) (v : ℝ) :
    linePsi p v = p.κ * p.β * (p.α * stageWeight p / ((p.δ₁ + p.μ) * (p.δ₂ + p.μ))) *
        (p.μ * (1 - p.κ) / (p.α + p.μ)) * v ^ 2 +
      (-(p.ε * p.κ) - p.ε₁ * (p.μ * (1 - p.κ) / (p.α + p.μ)) - (p.ω + p.μ) -
        p.κ * p.β * (p.α * stageWeight p / ((p.δ₁ + p.μ) * (p.δ₂ + p.μ))) *
          (p.μ * (1 - poolStar p) / (p.α + p.μ))) * v +
      (p.ε * poolStar p + p.ε₁ * (p.μ * (1 - poolStar p) / (p.α + p.μ))) := by
  unfold linePsi lineE
  ring

-- A quadratic with nonnegative leading coefficient and two distinct roots `a`, `b` is nonnegative
-- at every point `c` with `a, b ≤ c`.
private theorem quad_nonneg_of_two_roots {A B C a b c : ℝ} (hA : 0 ≤ A) (hab : a ≠ b)
    (ha : A * a ^ 2 + B * a + C = 0) (hb : A * b ^ 2 + B * b + C = 0) (hac : a ≤ c)
    (hbc : b ≤ c) : 0 ≤ A * c ^ 2 + B * c + C := by
  have hB : B = -(A * (a + b)) := by
    have h : (a - b) * (A * (a + b) + B) = 0 := by linear_combination ha - hb
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hab
    · linarith
  have hC : C = A * a * b := by
    rw [hB] at ha
    linear_combination ha
  have e : A * c ^ 2 + B * c + C = A * ((c - a) * (c - b)) := by rw [hB, hC]; ring
  rw [e]
  exact mul_nonneg hA (mul_nonneg (sub_nonneg.2 hac) (sub_nonneg.2 hbc))

private theorem lineE_zero_pos {p : Params} (hp : p.IsAdmissible) (h : 1 < R0 p) :
    0 < lineE p 0 := by
  obtain ⟨-, -, hσs⟩ := poolStar_bounds hp h
  have := pool_le_one hp
  rw [lineE, mul_zero, sub_zero]
  exact div_pos (mul_pos hp.μ_pos (by linarith)) (add_pos hp.α_pos hp.μ_pos)

-- Beyond any two points with `E > 0` the `V`-equation becomes negative, before `E` vanishes.
private theorem exists_linePsi_neg {p : Params} (hp : p.IsAdmissible) (h : 1 < R0 p) {a b : ℝ}
    (ha : 0 < lineE p a) (hb : 0 < lineE p b) :
    ∃ c, a ≤ c ∧ b ≤ c ∧ linePsi p c < 0 ∧ ∀ v, v < c → 0 < lineE p v := by
  obtain ⟨hbw, hσ, hσs⟩ := poolStar_bounds hp h
  have hs1 := pool_le_one hp
  have hμ := hp.μ_pos; have hα := hp.α_pos; have hd := hp.denom_pos
  have hωμ : 0 < p.ω + p.μ := by have := hp.ω_nonneg; linarith
  have hj : 0 ≤ p.α * stageWeight p / ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) := by
    obtain ⟨-, h1, h2, -⟩ := stage_pos hp
    exact div_nonneg (mul_nonneg hα.le (stageWeight_pos hp).le) (mul_pos h1 h2).le
  rcases hp.κ_le_one.lt_or_eq with hκ | hκ
  · have hκ' : 0 < 1 - p.κ := sub_pos.2 hκ
    have hEv (v : ℝ) : lineE p v = p.μ * (1 - p.κ) * ((1 - poolStar p) / (1 - p.κ) - v) /
        (p.α + p.μ) := by
      rw [lineE]
      field_simp
    refine ⟨(1 - poolStar p) / (1 - p.κ), ?_, ?_, ?_, fun v hv => ?_⟩
    · by_contra hc
      push Not at hc
      have := hEv a
      have : lineE p a < 0 := by
        rw [this]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hμ hκ') (by linarith))
          (add_pos hα hμ)
      linarith
    · by_contra hc
      push Not at hc
      have := hEv b
      have : lineE p b < 0 := by
        rw [this]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hμ hκ') (by linarith))
          (add_pos hα hμ)
      linarith
    · have h0 : lineE p ((1 - poolStar p) / (1 - p.κ)) = 0 := by rw [hEv, sub_self]; simp
      rw [linePsi, h0]
      simp only [mul_zero, add_zero, sub_zero]
      have hlt : poolStar p * (p.ε + p.ω + p.μ) < p.ω + p.μ + p.κ * p.ε := by
        rw [susceptiblePool_eq, lt_div_iff₀ hd] at hσs
        exact hσs
      have key : p.ε * (poolStar p - p.κ * ((1 - poolStar p) / (1 - p.κ))) -
          (p.ω + p.μ) * ((1 - poolStar p) / (1 - p.κ)) =
          (poolStar p * (p.ε + p.ω + p.μ) - (p.ω + p.μ + p.κ * p.ε)) / (1 - p.κ) := by
        field_simp
        ring
      rw [key]
      exact div_neg_of_neg_of_pos (by linarith) hκ'
    · rw [hEv]
      exact div_pos (mul_pos (mul_pos hμ hκ') (by linarith)) (add_pos hα hμ)
  · have hE (v : ℝ) : lineE p v = lineE p 0 := by rw [lineE, lineE, hκ]; ring
    have he0 := lineE_zero_pos hp h
    have hnum : 0 < p.ε * poolStar p + p.ε₁ * lineE p 0 + 1 := by
      have := mul_nonneg hp.ε_nonneg hσ.le; have := mul_nonneg hp.ε₁_nonneg he0.le; linarith
    set M := (p.ε * poolStar p + p.ε₁ * lineE p 0 + 1) / (p.ω + p.μ) with hMdef
    have hM : 0 < M := div_pos hnum hωμ
    have hMe : (p.ω + p.μ) * M = p.ε * poolStar p + p.ε₁ * lineE p 0 + 1 := by
      rw [hMdef]; field_simp
    refine ⟨max (max a b) M, le_max_of_le_left (le_max_left a b),
      le_max_of_le_left (le_max_right a b), ?_, fun v _ => (hE v).symm ▸ he0⟩
    have hc : M ≤ max (max a b) M := le_max_right _ _
    have hc0 : 0 ≤ max (max a b) M := hM.le.trans hc
    rw [linePsi, hE, hκ]
    have t1 := mul_le_mul_of_nonneg_left hc hωμ.le
    have t2 := mul_nonneg hp.ε_nonneg hc0
    have t3 : 0 ≤ 1 * p.β * max (max a b) M *
        (p.α * stageWeight p / ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) * lineE p 0) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_one hp.β_nonneg) hc0) (mul_nonneg hj he0.le)
    nlinarith

private theorem eq_linePoint_of_endemic {p : Params} (hp : p.IsAdmissible) (h : 1 < R0 p)
    {x : State} (hf : field p x = 0) (hE : 0 < E[x]) :
    x = linePoint p V[x] ∧ linePsi p V[x] = 0 ∧ 0 < lineE p V[x] := by
  obtain ⟨hI, hL, h3, h4, h5⟩ := endemic_rel hf hE
  obtain ⟨hbw, -, -⟩ := poolStar_bounds hp h
  obtain ⟨-, h1, h2, -⟩ := stage_pos hp
  have hσ : S[x] + p.κ * V[x] = poolStar p := by
    rw [poolStar, eq_div_iff hbw.ne']
    linear_combination h3
  have hS : S[x] = poolStar p - p.κ * V[x] := by linarith
  have hEl : E[x] = lineE p V[x] := by
    rw [lineE, eq_div_iff (add_pos hp.α_pos hp.μ_pos).ne']
    rw [hS] at h4
    linear_combination h4
  have hIe : I[x] = p.α * p.γ * lineE p V[x] / (p.δ₁ + p.μ) := by
    rw [← hEl, eq_div_iff h1.ne']
    linear_combination hI
  have hLe : L[x] = p.α * (1 - p.γ) * lineE p V[x] / (p.δ₂ + p.μ) := by
    rw [← hEl, eq_div_iff h2.ne']
    linear_combination hL
  have hJ : p.α * p.γ * lineE p V[x] / (p.δ₁ + p.μ) +
      p.α * (1 - p.γ) * lineE p V[x] / (p.δ₂ + p.μ) =
      p.α * stageWeight p * lineE p V[x] / ((p.δ₁ + p.μ) * (p.δ₂ + p.μ)) := by
    unfold stageWeight
    field_simp
  refine ⟨state_ext hEl hIe hLe hS rfl, ?_, hEl ▸ hE⟩
  rw [hIe, hLe, hJ, hS, hEl] at h5
  rw [linePsi]
  linear_combination h5

/-- **Proposition 1, the unique endemic equilibrium.** For admissible parameters with `R₀ > 1` there
is exactly one equilibrium in `Ω` with `E > 0`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 2, Proposition 1 and
Appendix A. -/
theorem existsUnique_endemic {p : Params} (hp : p.IsAdmissible) (h : 1 < R0 p) :
    ∃! x : State, x ∈ feasible ∧ field p x = 0 ∧ 0 < E[x] := by
  have he0 := lineE_zero_pos hp h
  obtain ⟨hbw, hσ, -⟩ := poolStar_bounds hp h
  obtain ⟨c, hc0, -, hψc, hpos⟩ := exists_linePsi_neg hp h he0 he0
  have hcont : Continuous (linePsi p) := by
    unfold linePsi lineE
    fun_prop
  have hψ0 : 0 ≤ linePsi p 0 := by
    rw [linePsi]
    have := mul_nonneg hp.ε_nonneg hσ.le
    have := mul_nonneg hp.ε₁_nonneg he0.le
    simp only [mul_zero, sub_zero, zero_mul]
    linarith
  obtain ⟨v, ⟨hv0, hvc⟩, hv⟩ := intermediate_value_Icc' hc0 hcont.continuousOn ⟨hψc.le, hψ0⟩
  have hvc' : v < c := lt_of_le_of_ne hvc fun he => by rw [he] at hv; linarith
  refine ⟨linePoint p v, linePoint_spec hp h hv0 (hpos v hvc') hv, ?_⟩
  rintro y ⟨hy, hfy, hEy⟩
  obtain ⟨hyeq, hψy, hEy'⟩ := eq_linePoint_of_endemic hp h hfy hEy
  rw [hyeq]
  congr 1
  by_contra hne
  obtain ⟨c', h1, h2, hψc', -⟩ := exists_linePsi_neg hp h hEy' (hpos v hvc')
  obtain ⟨-, hd1, hd2, -⟩ := stage_pos hp
  have hA : 0 ≤ p.κ * p.β * (p.α * stageWeight p / ((p.δ₁ + p.μ) * (p.δ₂ + p.μ))) *
      (p.μ * (1 - p.κ) / (p.α + p.μ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp.κ_nonneg hp.β_nonneg)
      (div_nonneg (mul_nonneg hp.α_pos.le (stageWeight_pos hp).le) (mul_pos hd1 hd2).le))
      (div_nonneg (mul_nonneg hp.μ_pos.le (sub_nonneg.2 hp.κ_le_one))
        (add_pos hp.α_pos hp.μ_pos).le)
  have := quad_nonneg_of_two_roots hA hne ((linePsi_eq p V[y]).symm.trans hψy)
    ((linePsi_eq p v).symm.trans hv) h1 h2
  linarith [linePsi_eq p c']

-- A function with `W' ≥ c W` (`c > 0`) on `[0, ∞)` and `W(0) > 0` exceeds every bound.
private theorem exists_le_of_hasDerivAt_ge {W W' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hW : ∀ t, 0 ≤ t → HasDerivAt W (W' t) t) (hlow : ∀ t, 0 ≤ t → c * W t ≤ W' t)
    (h0 : 0 < W 0) (M : ℝ) : ∃ t, 0 ≤ t ∧ M ≤ W t := by
  set f : ℝ → ℝ := fun t => W t * Real.exp (-(c * t)) with hf
  have hfd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (W' t * Real.exp (-(c * t)) + W t * (Real.exp (-(c * t)) * (-c))) t := by
    have he : HasDerivAt (fun t => Real.exp (-(c * t))) (Real.exp (-(c * t)) * (-c)) t := by
      simpa using ((hasDerivAt_id t).const_mul c).neg.exp
    exact (hW t ht).mul he
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hfd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hfd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have h1 := hlow t (interior_subset ht)
    have h2 := Real.exp_pos (-(c * t))
    have e : W' t * Real.exp (-(c * t)) + W t * (Real.exp (-(c * t)) * (-c)) =
        (W' t - c * W t) * Real.exp (-(c * t)) := by ring
    rw [e]
    exact mul_nonneg (by linarith) h2.le
  set T := |M| / (W 0 * c) with hT
  have hT0 : 0 ≤ T := div_nonneg (abs_nonneg M) (mul_pos h0 hc).le
  have hcT : W 0 * (c * T) = |M| := by rw [hT]; field_simp
  have h1 := hmono self_mem_Ici hT0 hT0
  simp only [hf, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
  have h2 : W T * Real.exp (-(c * T)) * Real.exp (c * T) = W T := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h3 : W 0 * Real.exp (c * T) ≤ W T := by
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h4 : W 0 * (c * T + 1) ≤ W 0 * Real.exp (c * T) :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) h0.le
  refine ⟨T, hT0, ?_⟩
  have := le_abs_self M
  nlinarith

/-- **Theorem 1, the disease-free equilibrium repels infected states.** For admissible parameters
with `R₀ > 1` there is `η > 0` such that every forward solution that starts in `Ω` with
`E + I + L > 0` is at distance at least `η` from `P₀` at some time `t ≥ 0`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 1 and
Appendix B. -/
theorem dfe_unstable_of_one_lt_R0 {p : Params} (hp : p.IsAdmissible) (h : 1 < R0 p) :
    ∃ η > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      0 < E[x 0] + I[x 0] + L[x 0] → ∃ t, 0 ≤ t ∧ η ≤ ‖x t - dfe p‖ := by
  obtain ⟨hk, h1, h2, hρμ⟩ := stage_pos hp
  obtain ⟨hbw, -, -⟩ := poolStar_bounds hp h
  have hα := hp.α_pos; have hw := stageWeight_pos hp
  have hβ : 0 < p.β := by
    by_contra hb
    push Not at hb
    have : p.β * p.α * stageWeight p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hb hα.le) hw.le
    linarith
  set s := susceptiblePool p with hsdef
  -- `G(σ) = ρμ - k + αγ β s / (σ + a₁) + α (1 - γ) β s / (σ + a₂) - σ` is positive at `0`
  set G : ℝ → ℝ := fun σ => p.ρ * p.μ - (p.α + p.ε₁ + p.μ) +
    p.α * p.γ * (p.β * s / (σ + (p.δ₁ + p.μ))) +
    p.α * (1 - p.γ) * (p.β * s / (σ + (p.δ₂ + p.μ))) - σ with hGdef
  have hG0 : 0 < G 0 := by
    have hR := R0_eq hp
    have hR' : (p.α + p.ε₁ + p.μ) < p.ρ * p.μ + p.β * s * p.α *
        (p.γ / (p.δ₁ + p.μ) + (1 - p.γ) / (p.δ₂ + p.μ)) := by
      rw [hR, one_lt_div hk] at h
      exact h
    simp only [hGdef, zero_add, sub_zero]
    have e : p.α * p.γ * (p.β * s / (p.δ₁ + p.μ)) + p.α * (1 - p.γ) * (p.β * s / (p.δ₂ + p.μ)) =
        p.β * s * p.α * (p.γ / (p.δ₁ + p.μ) + (1 - p.γ) / (p.δ₂ + p.μ)) := by ring
    linarith
  have hGc : ContinuousAt G 0 := by
    simp only [hGdef]
    have : (0 : ℝ) + (p.δ₁ + p.μ) ≠ 0 := by linarith
    have : (0 : ℝ) + (p.δ₂ + p.μ) ≠ 0 := by linarith
    fun_prop (disch := assumption)
  obtain ⟨σ₀, hσG, hσ₀⟩ : ∃ σ₀, 0 < G σ₀ ∧ 0 < σ₀ :=
    (((hGc.eventually (lt_mem_nhds hG0)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hs : 0 < s := by
    rw [hsdef, susceptiblePool_eq]
    have := hp.denom_pos; have := hp.ω_nonneg; have := hp.μ_pos
    have := mul_nonneg hp.κ_nonneg hp.ε_nonneg
    exact div_pos (by linarith) (by linarith)
  set w₂ := p.β * s / (σ₀ + (p.δ₁ + p.μ)) with hw₂
  set w₃ := p.β * s / (σ₀ + (p.δ₂ + p.μ)) with hw₃
  have hw₂p : 0 < w₂ := div_pos (mul_pos hβ hs) (by linarith)
  have hw₃p : 0 < w₃ := div_pos (mul_pos hβ hs) (by linarith)
  have hw₂e : w₂ * (σ₀ + (p.δ₁ + p.μ)) = p.β * s := div_mul_cancel₀ _ (by linarith)
  have hw₃e : w₃ * (σ₀ + (p.δ₂ + p.μ)) = p.β * s := div_mul_cancel₀ _ (by linarith)
  have hEc : σ₀ ≤ p.ρ * p.μ - (p.α + p.ε₁ + p.μ) + p.α * p.γ * w₂ + p.α * (1 - p.γ) * w₃ := by
    simp only [hGdef] at hσG
    linarith
  set m := min w₂ w₃ with hm
  have hm0 : 0 < m := lt_min hw₂p hw₃p
  set η := σ₀ * m / (4 * p.β) with hηdef
  have hη : 0 < η := div_pos (mul_pos hσ₀ hm0) (by linarith)
  have hβη : 4 * p.β * η = σ₀ * m := by rw [hηdef]; field_simp
  refine ⟨η, hη, fun x hx hx0 hinf => ?_⟩
  by_contra hcon
  push Not at hcon
  set c := σ₀ / 2 with hc
  have hc0 : 0 < c := by linarith
  set W : ℝ → ℝ := fun t => E[x t] + w₂ * I[x t] + w₃ * L[x t] with hW
  have hfeas (t : ℝ) (ht : 0 ≤ t) : x t ∈ feasible := hx.mem_feasible hp hx0 ht
  have hcoord (t : ℝ) (ht : 0 ≤ t) (i : (Fin 1 ⊕ Fin 2) ⊕ Fin 2) : |x t i - dfe p i| < η :=
    lt_of_le_of_lt (by simpa using norm_le_pi_norm (x t - dfe p) i) (hcon t ht)
  have hWd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt W (field p (x t) (Sum.inl (Sum.inl 0)) +
      w₂ * field p (x t) (Sum.inl (Sum.inr 0)) + w₃ * field p (x t) (Sum.inl (Sum.inr 1))) t :=
    ((hasDerivAt_pi.1 (hx t ht) _).add ((hasDerivAt_pi.1 (hx t ht) _).const_mul w₂)).add
      ((hasDerivAt_pi.1 (hx t ht) _).const_mul w₃)
  have hWlow (t : ℝ) (ht : 0 ≤ t) : c * W t ≤ field p (x t) (Sum.inl (Sum.inl 0)) +
      w₂ * field p (x t) (Sum.inl (Sum.inr 0)) + w₃ * field p (x t) (Sum.inl (Sum.inr 1)) := by
    obtain ⟨hx0', -⟩ := hfeas t ht
    have hE := hx0' (Sum.inl (Sum.inl 0)); have hI := hx0' (Sum.inl (Sum.inr 0))
    have hL := hx0' (Sum.inl (Sum.inr 1))
    have hS := (abs_lt.1 (hcoord t ht (Sum.inr 0))).1
    have hV := (abs_lt.1 (hcoord t ht (Sum.inr 1))).1
    simp only [dfe, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hS hV
    have hT : s - 2 * η ≤ S[x t] + p.κ * V[x t] := by
      have := mul_le_mul_of_nonneg_left hV.le hp.κ_nonneg
      have := mul_le_of_le_one_left hη.le hp.κ_le_one
      rw [hsdef, susceptiblePool]
      linarith
    have hTβ : p.β * (s - 2 * η) ≤ p.β * (S[x t] + p.κ * V[x t]) :=
      mul_le_mul_of_nonneg_left hT hβ.le
    have hmw₂ : m ≤ w₂ := min_le_left _ _
    have hmw₃ : m ≤ w₃ := min_le_right _ _
    have cI : 0 ≤ p.β * (S[x t] + p.κ * V[x t]) - w₂ * (p.δ₁ + p.μ) - c * w₂ := by
      have := mul_le_mul_of_nonneg_left hmw₂ hσ₀.le
      have e : c * w₂ = σ₀ * w₂ / 2 := by rw [hc]; ring
      linarith
    have cL : 0 ≤ p.β * (S[x t] + p.κ * V[x t]) - w₃ * (p.δ₂ + p.μ) - c * w₃ := by
      have := mul_le_mul_of_nonneg_left hmw₃ hσ₀.le
      have e : c * w₃ = σ₀ * w₃ / 2 := by rw [hc]; ring
      linarith
    have cE : 0 ≤ p.ρ * p.μ - (p.α + p.ε₁ + p.μ) + p.α * p.γ * w₂ + p.α * (1 - p.γ) * w₃ - c := by
      linarith
    have key : field p (x t) (Sum.inl (Sum.inl 0)) + w₂ * field p (x t) (Sum.inl (Sum.inr 0)) +
        w₃ * field p (x t) (Sum.inl (Sum.inr 1)) - c * W t =
        E[x t] * (p.ρ * p.μ - (p.α + p.ε₁ + p.μ) + p.α * p.γ * w₂ + p.α * (1 - p.γ) * w₃ - c) +
        I[x t] * (p.β * (S[x t] + p.κ * V[x t]) - w₂ * (p.δ₁ + p.μ) - c * w₂) +
        L[x t] * (p.β * (S[x t] + p.κ * V[x t]) - w₃ * (p.δ₂ + p.μ) - c * w₃) := by
      simp only [field_E, field_I, field_L, hW]
      ring
    have := mul_nonneg hE cE; have := mul_nonneg hI cI; have := mul_nonneg hL cL
    linarith
  -- `W(0) > 0`
  obtain ⟨hx00, -⟩ := hx0
  have hW0 : 0 < W 0 := by
    have hE := hx00 (Sum.inl (Sum.inl 0)); have hI := hx00 (Sum.inl (Sum.inr 0))
    have hL := hx00 (Sum.inl (Sum.inr 1))
    set m' := min 1 m
    have hm' : 0 < m' := lt_min one_pos hm0
    have t1 : m' * E[x 0] ≤ E[x 0] := mul_le_of_le_one_left hE (min_le_left _ _)
    have t2 : m' * I[x 0] ≤ w₂ * I[x 0] :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hI
    have t3 : m' * L[x 0] ≤ w₃ * L[x 0] :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hL
    have := mul_pos hm' hinf
    simp only [hW]
    nlinarith
  obtain ⟨T, hT0, hTW⟩ := exists_le_of_hasDerivAt_ge hc0 hWd hWlow hW0 ((1 + w₂ + w₃) * η)
  have hE := hcoord T hT0 (Sum.inl (Sum.inl 0))
  have hI := hcoord T hT0 (Sum.inl (Sum.inr 0))
  have hL := hcoord T hT0 (Sum.inl (Sum.inr 1))
  simp only [dfe, Sum.elim_inl, Pi.zero_apply, sub_zero] at hE hI hL
  have := mul_lt_mul_of_pos_left (abs_lt.1 hI).2 hw₂p
  have := mul_lt_mul_of_pos_left (abs_lt.1 hL).2 hw₃p
  simp only [hW] at hTW
  linarith [(abs_lt.1 hE).2]

/-- **Theorem 1, instability of the disease-free equilibrium.** For admissible parameters with
`R₀ > 1` there is `η > 0` such that, for every `δ > 0`, some forward solution starts in `Ω` within
`δ` of `P₀` and is at distance at least `η` from `P₀` at some time `t ≥ 0`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 1 and
Appendix B. -/
theorem dfe_unstable {p : Params} (hp : p.IsAdmissible) (h : 1 < R0 p) :
    ∃ η > 0, ∀ δ > 0, ∃ x : ℝ → State, IsSolution p x ∧ x 0 ∈ feasible ∧ ‖x 0 - dfe p‖ < δ ∧
      ∃ t, 0 ≤ t ∧ η ≤ ‖x t - dfe p‖ := by
  obtain ⟨η, hη, hrep⟩ := dfe_unstable_of_one_lt_R0 hp h
  refine ⟨η, hη, fun δ hδ => ?_⟩
  have hd := hp.denom_pos
  have hS0 : 0 < S0 p := div_pos (by linarith [hp.ω_nonneg, hp.μ_pos]) hd
  set r := min (δ / 2) (S0 p) with hr
  have hr0 : 0 < r := lt_min (half_pos hδ) hS0
  set x₀ : State := Sum.elim (Sum.elim ![r] ![0, 0]) ![S0 p - r, V0 p] with hx₀
  have hx₀f : x₀ ∈ feasible := by
    refine ⟨?_, ?_⟩
    · simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, hx₀, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨⟨hr0.le, le_rfl, le_rfl⟩, sub_nonneg.2 (min_le_right _ _),
        div_nonneg hp.ε_nonneg hd.le⟩
    · rw [sum_state]
      simp only [hx₀, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have : S0 p + V0 p = 1 := by
        rw [S0, V0, ← add_div, div_eq_one_iff_eq hd.ne']
        ring
      linarith
  obtain ⟨x, hx0, hx⟩ := exists_isSolution hp hx₀f
  have hnorm : ‖x₀ - dfe p‖ < δ := by
    have hle : ‖x₀ - dfe p‖ ≤ r := by
      refine (pi_norm_le_iff_of_nonneg hr0.le).2 ?_
      simp only [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two, hx₀, dfe, Pi.sub_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply, Real.norm_eq_abs]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [sub_zero, abs_of_pos hr0]
      · rw [sub_zero, abs_zero]; exact hr0.le
      · rw [sub_zero, abs_zero]; exact hr0.le
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr0]
      · rw [sub_self, abs_zero]; exact hr0.le
    have := min_le_left (δ / 2) (S0 p)
    linarith
  have hx0f : x 0 ∈ feasible := by rw [hx0]; exact hx₀f
  refine ⟨x, hx, hx0f, by rw [hx0]; exact hnorm, hrep x hx hx0f ?_⟩
  rw [hx0]
  simp only [hx₀, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linarith

end Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination
