/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal

/-!
# Fokker–Planck control of a stochastic SIR model

Parkinson and Roy control the SIR model with birth rate `b`, death rate `δ`, infection rate `β`
and recovery rate `γ` through three time-dependent controls `u = (α, η, v)`: a reduction `α` of
infectivity, an extra removal rate `η` of infecteds and a vaccination rate `v` of susceptibles.
With Itô noise of intensities `σ_S`, `σ_I` depending on `(S, I)` and the controls, the density
`f(x, t)` of `X = (S, I)` on a bounded domain `Ω ⊆ ℝ²` that is positively invariant for the
noisy system solves the Fokker–Planck equation
`∂ₜf + ∇ · (F(x, u) f) = ½ ∑ⱼ ∂ⱼ²(σⱼ²(x, u) f)` with zero-flux boundary condition, and the
controls are chosen to minimize `J(f, u) = ∫₀ᵀ ℓ(u) + ∫_Ω K f(T) + ∫₀ᵀ ∫_Ω G f`. This module
defines the model, the admissible controls, the states, the cost, the adjoint states and the
Pontryagin Hamiltonian; weak solutions of the no-flux problem with state-dependent diffusion and
their conservation of mass are those of `MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal`.
`WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted` states well-posedness,
the existence of optimal controls and the minimum principle.

* `Params`: the rates `b`, `δ`, `β`, `γ`; `drift P x w`, the drift `F(x, w)` at control values
  `w = (α, η, v)`.
* `controlBox ub`, the box `R_U = [0, α_max] × [0, η_max] × [0, v_max]`, and
  `admissibleControls T ub M`, the controls with values in `R_U` on `[0, T]` whose components
  have total variation at most `M` there.
* `IsStateSolution P σsq Ω T U f₀ f`: `f` is a weak solution of the no-flux Fokker–Planck problem
  (`IsDiagonalNoFluxWeakSolution`) for the drift field `V(t, x) = F(x, U(t))` and the diffusion
  coefficients `σⱼ²(x, U(t))`.
* `cost ℓ K G Ω T f U`, the cost `J(f, U)`.
* `IsAdjointSolution P σsq Ω T U K G q Dq D2q`: `q` is a weak solution of the backward adjoint
  equation with terminal value `-K`, `Dq` and `D2q` its weak first and pure second spatial
  derivatives.
* `hamiltonian P σsq ℓ Ω f Dq D2q w`, the Pontryagin Hamiltonian `H` at control value `w`.

## Main results

* `drift_sub_drift_zero`: the controls enter the drift affinely.
* `const_mem_admissibleControls`: a constant control with values in `R_U` is admissible.
* `integral_abs_eq_one_of_nonneg`: a nonnegative state with initial density of unit mass has
  `‖f(t)‖_{L¹(Ω)} = 1` for every `t ∈ [0, T]`.

## Conventions

* `ℝ² = EuclideanSpace ℝ (Fin 2)` with coordinates `x 0 = S` and `x 1 = I`; control values are
  `w : Fin 3 → ℝ` with `w 0 = α`, `w 1 = η` and `w 2 = v`, and a control is a map
  `U : ℝ → Fin 3 → ℝ`.
* The noise enters only through the squared intensities `σsq x w = (σ_S², σ_I²)` at state `x`
  and control value `w`.
* A time-dependent function is a map `f : ℝ → ℝ² → ℝ`, `f t` being its profile at time `t`;
  space-time integrals are over `cylinder T Ω = (0, T) × Ω` (time first) with Lebesgue
  measure, and `G t x` is the running penalty `G(x, t)`.
* Total variation is the pointwise variation `eVariationOn` on `[0, T]`.
* Integrals are Lebesgue integrals, `0` for an integrand that is not integrable.

## References

* C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
  arXiv:2601.20181 (2026): Section 2 (the controlled SIR model (1), the stochastic system (2),
  the Fokker–Planck equation (6) with the flux (7), Proposition 2.1, the admissible controls
  (10) and the cost (12)) and Section 3 (Theorem 3.1, the adjoint equation (17),
  Proposition 3.1, the Hamiltonian (18) and Theorem 3.2). Published in *Journal of
  Mathematical Biology* 93 (2026) 47, <https://doi.org/10.1007/s00285-026-02462-7>.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder IsWeakDerivOn MemCSobolev)
open MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal
  (IsDiagonalNoFluxWeakSolution integral_eq_integral_initial)

@[expose] public section

namespace Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl

/-- **Rates of the controlled SIR model.** The birth rate `b`, the natural death rate `δ`, the
infection rate `β` and the recovery rate `γ`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, (1). -/
structure Params where
  b : ℝ
  δ : ℝ
  β : ℝ
  γ : ℝ

/-- **Drift of the controlled SIR model.** For rates `P`, a state `x = (S, I)` and control values
`w = (α, η, v)`, the drift `F(x, w) ∈ ℝ²` has the components

* `F₁ = b - (1 - α) β S I - (v + δ) S`,
* `F₂ = (1 - α) β S I - (γ + η + δ) I`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, the drift of (2). -/
noncomputable def drift (P : Params) (x : E 2) (w : Fin 3 → ℝ) : E 2 :=
  WithLp.toLp 2 ![P.b - (1 - w 0) * P.β * x 0 * x 1 - (w 2 + P.δ) * x 0,
    (1 - w 0) * P.β * x 0 * x 1 - (P.γ + w 1 + P.δ) * x 1]

/-- **Control box.** For bounds `ub = (α_max, η_max, v_max)`, the box `R_U` of control values
`w : Fin 3 → ℝ` with `0 ≤ w i ≤ ub i` for `i = 0, 1, 2`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, the rectangle `R_U` before (10). -/
def controlBox (ub : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {w | ∀ i, 0 ≤ w i ∧ w i ≤ ub i}

/-- **Admissible controls.** For a final time `T`, bounds `ub` and a variation bound `M`, the set
`U_ad` of controls `U : ℝ → Fin 3 → ℝ` with `U t ∈ controlBox ub` for every `t ∈ [0, T]` and whose
components `t ↦ U t i` have total variation (`eVariationOn`) at most `M` on `[0, T]`; values at
times outside `[0, T]` are unconstrained.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, the rectangle `R_U` and the admissible set (10) with the total
variation (11). -/
def admissibleControls (T : ℝ) (ub : Fin 3 → ℝ) (M : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {U | (∀ t ∈ Icc 0 T, U t ∈ controlBox ub) ∧
    ∀ i, eVariationOn (fun t => U t i) (Icc 0 T) ≤ ENNReal.ofReal M}

/-- **State of the Fokker–Planck control problem.** For rates `P`, squared noise intensities
`σsq x w = (σ_S², σ_I²)`, a set `Ω ⊆ ℝ²`, a final time `T`, a control `U` and an initial density
`f₀`, `f` is a state for `U` if it is a weak solution of the no-flux Fokker–Planck problem
(`IsDiagonalNoFluxWeakSolution`) with the drift field `V(t, x) = F(x, U(t))` (`drift`) and the
diffusion coefficients `aⱼ(t, x) = σⱼ²(x, U(t))`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, the Fokker–Planck equation (6) with the flux (7) and the zero-flux
boundary condition. -/
def IsStateSolution (P : Params) (σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ) (Ω : Set (E 2))
    (T : ℝ) (U : ℝ → Fin 3 → ℝ) (f₀ : E 2 → ℝ) (f : ℝ → E 2 → ℝ) : Prop :=
  IsDiagonalNoFluxWeakSolution Ω T (fun t x j => σsq x (U t) j) (fun t x => drift P x (U t)) f₀ f

/-- **Cost functional.** For an intervention cost `ℓ`, a terminal penalty `K`, a running penalty
`G` (`G t x = G(x, t)`), a set `Ω ⊆ ℝ²`, a final time `T`, a density `f` and a control `U`,
`J(f, U) = ∫₀ᵀ ℓ(U(t)) dt + ∫_Ω K(x) f(x, T) dx + ∫₀ᵀ ∫_Ω G(x, t) f(x, t) dx dt`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, (12). -/
noncomputable def cost (ℓ : (Fin 3 → ℝ) → ℝ) (K : E 2 → ℝ) (G : ℝ → E 2 → ℝ) (Ω : Set (E 2))
    (T : ℝ) (f : ℝ → E 2 → ℝ) (U : ℝ → Fin 3 → ℝ) : ℝ :=
  (∫ t in Ioo 0 T, ℓ (U t)) + (∫ x in Ω, K x * f T x) +
    ∫ z in cylinder T Ω, G z.1 z.2 * f z.1 z.2

/-- **Adjoint state.** For rates `P`, squared noise intensities `σsq`, a set `Ω ⊆ ℝ²`, a final
time `T`, a control `U`, a terminal penalty `K` and a running penalty `G`, a map
`q : ℝ → ℝ² → ℝ` with fields `Dq`, `D2q` is a weak solution of the adjoint equation
`-∂ₜq - F(x, U) · ∇q - ½ ∑ⱼ σⱼ²(x, U) ∂ⱼ²q + G = 0` in `Q = (0, T) × Ω` with
`q(T) = -K` and `(σⱼ² ∂ⱼq)ⱼ · n̂ = 0` on `∂Ω` if

* `K ∈ L²(Ω)`, `q ∈ C([0, T]; L²(Ω))` (`MemCSobolev 0`), `q ∈ L²(Q)`, and `Dq j`, `D2q j` lie in
  `L²(Q)` for every `j`;
* for almost every `t ∈ (0, T)` and every `j`, `Dq j t` is the weak partial derivative `∂ⱼ(q t)`
  and `D2q j t` the weak second partial derivative `∂ⱼ²(q t)` on `Ω` (`IsWeakDerivOn` with the
  multi-indices `Pi.single j 1` and `Pi.single j 2`);
* for every test function `ψ` on `ℝ²` (`IsTestFunctionOn univ`) and every `t ∈ [0, T]`,
  `∫_Ω q(t) ψ = -∫_Ω K ψ - ∫ₜᵀ ∫_Ω (G ψ - ψ F · Dq + ½ ∑ⱼ Dⱼq ((∂ⱼσⱼ²) ψ + σⱼ² ∂ⱼψ)) dx dτ`,
  with `F` and `σⱼ²` evaluated at `U(τ)` and `∂ⱼσⱼ²` the classical partial derivative
  `partialDeriv j` of `x ↦ σⱼ²(x, U(τ))`.

The test functions `ψ` need not vanish on `∂Ω`. Integrals are Lebesgue integrals, `0` for an
integrand that is not integrable.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 3, the adjoint equation (17) with its zero-flux boundary condition and
Proposition 3.1. -/
def IsAdjointSolution (P : Params) (σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ) (Ω : Set (E 2))
    (T : ℝ) (U : ℝ → Fin 3 → ℝ) (K : E 2 → ℝ) (G : ℝ → E 2 → ℝ) (q : ℝ → E 2 → ℝ)
    (Dq D2q : Fin 2 → ℝ → E 2 → ℝ) : Prop :=
  MemLp K 2 (volume.restrict Ω) ∧ MemCSobolev 0 T Ω q ∧
    MemLp (Function.uncurry q) 2 (volume.restrict (cylinder T Ω)) ∧
    (∀ j, MemLp (Function.uncurry (Dq j)) 2 (volume.restrict (cylinder T Ω))) ∧
    (∀ j, MemLp (Function.uncurry (D2q j)) 2 (volume.restrict (cylinder T Ω))) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ j,
      IsWeakDerivOn Ω (Pi.single j 1) (q t) (Dq j t) ∧
        IsWeakDerivOn Ω (Pi.single j 2) (q t) (D2q j t)) ∧
    ∀ ψ : E 2 → ℝ, IsTestFunctionOn univ ψ → ∀ t ∈ Icc 0 T,
      ∫ x in Ω, q t x * ψ x = -(∫ x in Ω, K x * ψ x) -
        ∫ τ in Ioo t T, ∫ x in Ω,
          (G τ x * ψ x - ψ x * ∑ j, drift P x (U τ) j * Dq j τ x +
            ∑ j, Dq j τ x * (partialDeriv j (fun y => σsq y (U τ) j) x * ψ x +
              σsq x (U τ) j * partialDeriv j ψ x) / 2)

/-- **Pontryagin Hamiltonian.** For rates `P`, squared noise intensities `σsq`, an intervention
cost `ℓ`, a set `Ω ⊆ ℝ²`, a density profile `f`, fields `Dq` and `D2q` (the first and pure second
spatial derivatives of an adjoint profile `q`) and a control value `w`,
`H = ℓ(w) - ∫_Ω (f F(·, w) · ∇q + ½ ∑ⱼ f σⱼ²(·, w) ∂ⱼ²q) dx`, with `∇q = Dq` and `∂ⱼ²q = D2q j`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 3, (18). -/
noncomputable def hamiltonian (P : Params) (σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (ℓ : (Fin 3 → ℝ) → ℝ) (Ω : Set (E 2)) (f : E 2 → ℝ) (Dq D2q : Fin 2 → E 2 → ℝ)
    (w : Fin 3 → ℝ) : ℝ :=
  ℓ w - ∫ x in Ω, (f x * ∑ j, drift P x w j * Dq j x + ∑ j, f x * σsq x w j * D2q j x / 2)

/-- **The controls enter the drift affinely.** For all rates `P`, states `x = (S, I)` and control
values `w = (α, η, v)`, `F(x, w) - F(x, 0) = α (β S I, -β S I) + η (0, -I) + v (-S, 0)`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, the drift of (2). -/
theorem drift_sub_drift_zero (P : Params) (x : E 2) (w : Fin 3 → ℝ) :
    drift P x w - drift P x 0 =
      w 0 • WithLp.toLp 2 ![P.β * x 0 * x 1, -(P.β * x 0 * x 1)] +
        w 1 • WithLp.toLp 2 ![0, -x 1] + w 2 • WithLp.toLp 2 ![-x 0, 0] := by
  ext i
  fin_cases i <;> simp [drift] <;> ring

/-- **Constant controls are admissible.** For a final time `T`, bounds `ub`, every variation
bound `M` and a control value `w ∈ controlBox ub`, the constant control `t ↦ w` lies in
`admissibleControls T ub M`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, the admissible set (10). -/
theorem const_mem_admissibleControls {T M : ℝ} {ub w : Fin 3 → ℝ}
    (hw : w ∈ controlBox ub) : (fun _ => w) ∈ admissibleControls T ub M := by
  refine ⟨fun _ _ => hw, fun i => ?_⟩
  rw [eVariationOn.constant_on]
  · exact zero_le
  · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
    rfl

/-- **Unit `L¹` norm of nonnegative states.** Let `Ω ⊆ ℝ²` be bounded and measurable, and let `f`
be a state for a control `U` (`IsStateSolution`) whose initial density `f₀` has
`∫_Ω f₀ = 1`. If `t ∈ [0, T]` and `f(t) ≥ 0` almost everywhere in `Ω`, then
`‖f(t)‖_{L¹(Ω)} = ∫_Ω |f(x, t)| dx = 1`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, Proposition 2.1 (the unit `L¹` norm). -/
theorem integral_abs_eq_one_of_nonneg {P : Params} {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ}
    {Ω : Set (E 2)} (hΩ : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω) {T : ℝ}
    {U : ℝ → Fin 3 → ℝ} {f₀ : E 2 → ℝ} {f : ℝ → E 2 → ℝ} (hf : IsStateSolution P σsq Ω T U f₀ f)
    (h₁ : ∫ x in Ω, f₀ x = 1) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hpos : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f t x) : ∫ x in Ω, |f t x| = 1 := by
  rw [← h₁, ← integral_eq_integral_initial hΩ hΩm hf ht]
  exact integral_congr_ae (hpos.mono fun x hx => abs_of_nonneg hx)

end Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl
