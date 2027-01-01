/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultispeciesCHKS
public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardIdentification
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Nutrient control of a viscous Cahn–Hilliard–Keller–Segel tumour model

Gilardi, Signori and Sprekels study, on a bounded, connected, smooth domain `Ω ⊂ ℝ²` and on
`Q = Ω × (0, T)`, a tumour phase field `φ`, its chemical potential `μ` and a nutrient `σ`, driven by
a distributed nutrient supply `u`:

* `∂ₜφ - Δμ + m φ = γ(φ, σ)`;
* `τ ∂ₜφ - Δφ + F'(φ) - σ = μ`;
* `∂ₜσ - Δσ + ∇·(σ ∇φ) = σ - σ² + u`;

with homogeneous Neumann conditions, initial data `φ₀`, `σ₀`, and the logarithmic double well
`F(s) = (1 + s) ln(1 + s) + (1 - s) ln(1 - s) - c₀ s²`. The control minimizes the tracking cost
(2.18) over a box `U_ad` of admissible controls. This module gives, in Lean,

* `Model` and `Model.Assumptions`: the data and the hypotheses (2.2)–(2.7);
* `State`, `Model.StateClass` and `Model.IsSolution`: the solution class (2.8)–(2.10), with the
  norm of the stability estimate (2.15), and the variational problem (2.11)–(2.14);
* `ContDepBound`: the norms of the continuous-dependence estimate (2.17);
* `CostData`, `ControlBox`, `Model.cost`, `Model.admissibleControls`, `Model.IsOptimal` and
  `Model.controlBall`: the cost (2.18), the hypotheses (2.19), (2.20) and (2.22), the set `U_ad` of
  (2.21), the control problem (2.23) and the set `U_R` of (4.2);
* `YBound` and `Model.IsLinearizedSolution`: the norm of the space `𝒴` of (4.1) and the linearized
  system (4.6)–(4.9), with the coefficients (4.5);
* `Adjoint` and `Model.IsAdjointSolution`: the adjoint problem (4.22)–(4.26), with the coefficients
  (4.20) and the data (4.21).

## Conventions

* The spaces are those of `Domains.Biology.CancerGenomics.MultispeciesCHKS`: points of the cylinder
  `cyl Ω T = (0, T) × Ω` are written `(t, x)`, time first, and a `CylField` carries witnesses for
  its spatial weak derivatives (`dx`), its time derivative (`dt`) and the spatial weak derivatives
  of that (`dtdx`). `H = L²(Ω)`, `V = H¹(Ω)` and `W = {v ∈ H²(Ω) : ∂ₙv = 0}` are read through
  these witnesses, as there.
* `logPotential c₀` is the source's `F` on `[-1, 1]`, where the convention `0 ln 0 = 0` is Lean's
  `Real.log 0 = 0`. The source sets `F = +∞` outside `[-1, 1]`; solutions take
  values in `(-1, 1)` almost everywhere in `Q`, so there the formula enters only on null sets.
  `F'` and `F''` enter as `deriv` and `iteratedDeriv 2` of the formula.
* `w(t)` for a field with a time derivative in `L²(Q)` is `timeTrace w w₀ t`, the value at time `t`
  of the representative `w₀ + ∫₀ᵗ ∂ₜw` that `CylField.HasTimeDeriv` provides; the cost and the
  adjoint system use it at `t = T`.
* A time derivative in `L²(0, T; V*)`, with `V*` the dual of `V`, need not be a scalar space–time
  function. The equations
  that contain one, (4.8) and (4.23), (4.25), are written against space–time test functions, with
  the initial or terminal value of (4.9) and (4.26) brought in by integrating by parts in time;
  membership in `H¹(0, T; V*)` is the bound `TimeDerivDualBound` on the distributional time
  derivative.

## References

* G. Gilardi, A. Signori and J. Sprekels, *Nutrient control for a viscous Cahn–Hilliard–Keller–Segel
  model with logistic source describing tumor growth*, Discrete Contin. Dyn. Syst. Ser. S 16
  (2023), no. 12, 3552–3572, <https://doi.org/10.3934/dcdss.2023123>. Equation and theorem
  numbers refer to the preprint, arXiv:2309.09052v1 (2023): Section 1 (the system (1.2)–(1.6)),
  Section 2 ((2.1)–(2.23), Theorems 2.1 and 2.2) and Section 4 (the space `𝒴` (4.1), `U_R` (4.2),
  the linearized system (4.6)–(4.9) with the coefficients (4.5), Lemma 4.2, Theorem 4.3, the
  condition (4.19), and the adjoint problem (4.22)–(4.26) with the coefficients (4.20) and the data
  (4.21)).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.ViscousCHKSNutrientControl

open MeasureTheory Set
open scoped ENNReal

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.MultispeciesCHKS
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardIdentification (timeDeriv)

/-! ### The potential, the data and the hypotheses -/

/-- **Logarithmic potential, a double well for `c₀ > 1`.** For `c₀ : ℝ` and `r : ℝ`,
`logPotential c₀ r = (1 + r) ln(1 + r) + (1 - r) ln(1 - r) - c₀ r²`. On `[-1, 1]` it is the source's
`F`, with `0 ln 0 = 0` (Lean's `Real.log 0 = 0`); the source sets `F = +∞` outside `[-1, 1]`, where
solutions take values only on null sets.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.4). -/
noncomputable def logPotential (c₀ r : ℝ) : ℝ :=
  (1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r) - c₀ * r ^ 2

/-- **Data of the viscous Cahn–Hilliard–Keller–Segel model.** The domain `Ω ⊆ ℝ²`, the final time
`T`, the viscosity `τ`, the death rate `m`, the source function `γ(φ, σ)` (a function of the pair
`(φ, σ)`), the constant `c₀` of the potential, and the initial data `φ₀`, `σ₀`. Their conditions are
`Model.Assumptions`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (1.2)–(1.6) and
(2.2)–(2.7). -/
structure Model where
  /-- The domain `Ω ⊆ ℝ²`. -/
  Ω : Set (E 2)
  /-- The final time `T`. -/
  T : ℝ
  /-- The viscosity `τ` of the Cahn–Hilliard equation. -/
  τ : ℝ
  /-- The death rate `m` of the tumour phase. -/
  m : ℝ
  /-- The source function `γ`, evaluated at `(φ, σ)`. -/
  γ : ℝ × ℝ → ℝ
  /-- The constant `c₀` of the logarithmic potential. -/
  c₀ : ℝ
  /-- The initial phase field `φ₀`. -/
  φ₀ : E 2 → ℝ
  /-- The initial nutrient `σ₀`. -/
  σ₀ : E 2 → ℝ

namespace Model

variable (M : Model)

/-- **Space–time cylinder.** `Q = (0, T) × Ω`, with points `(t, x)` written time first; the source
writes `Q = Ω × (0, T)`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), Section 1. -/
def Q : Set (ℝ × E 2) := cyl M.Ω M.T

/-- **The potential of the model.** `F = logPotential c₀`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.4). -/
noncomputable def F : ℝ → ℝ := logPotential M.c₀

/-- **Hypotheses of the model.** `Ω ⊆ ℝ²` is a smooth bounded domain (`IsSmoothBoundedDomain`)
and connected, and `T > 0`; (2.2) `τ, m > 0`; (2.3) `γ ∈ C²(ℝ²)` with bounded first and second
derivatives, and `|γ| ≤ c` on `ℝ²` for some `c < m` (that is, `sup |γ| < m`, which also makes `γ`
bounded); (2.4) `c₀ > 1`; (2.6) `φ₀ ∈ H³(Ω) ∩ W` and `‖φ₀‖_{L^∞(Ω)} < 1`; (2.7)
`σ₀ ∈ V ∩ L^∞(Ω)` and `σ₀ ≥ 0` almost everywhere in `Ω`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), Section 1 (`T > 0`),
Section 2 (`Ω` bounded, connected and smooth) and (2.2)–(2.7). -/
structure Assumptions : Prop where
  /-- `Ω` is a smooth bounded domain of `ℝ²`. -/
  domain : IsSmoothBoundedDomain M.Ω
  /-- `Ω` is connected. -/
  connected : IsConnected M.Ω
  /-- The final time is positive. -/
  T_pos : 0 < M.T
  /-- (2.2) `τ > 0`. -/
  τ_pos : 0 < M.τ
  /-- (2.2) `m > 0`. -/
  m_pos : 0 < M.m
  /-- (2.3) `γ ∈ C²(ℝ²)`. -/
  γ_contDiff : ContDiff ℝ 2 M.γ
  /-- (2.3) `sup |γ| < m`. -/
  γ_sup_lt : ∃ c < M.m, ∀ p, |M.γ p| ≤ c
  /-- (2.3) The first derivative of `γ` is bounded. -/
  fderiv_γ_bounded : ∃ C : ℝ, ∀ p, ‖fderiv ℝ M.γ p‖ ≤ C
  /-- (2.3) The second derivative of `γ` is bounded. -/
  iteratedFDeriv_γ_bounded : ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ 2 M.γ p‖ ≤ C
  /-- (2.4) `c₀ > 1`. -/
  c₀_gt : 1 < M.c₀
  /-- (2.6) `φ₀ ∈ H³(Ω)`. -/
  φ₀_memH3 : MemSobolev M.Ω 3 2 M.φ₀
  /-- (2.6) `φ₀ ∈ W`. -/
  φ₀_memW : MemW M.Ω M.φ₀
  /-- (2.6) `‖φ₀‖_{L^∞(Ω)} < 1`. -/
  φ₀_lt_one : eLpNorm M.φ₀ ⊤ (volume.restrict M.Ω) < 1
  /-- (2.7) `σ₀ ∈ V = H¹(Ω)`. -/
  σ₀_memV : MemSobolev M.Ω 1 2 M.σ₀
  /-- (2.7) `σ₀ ∈ L^∞(Ω)`. -/
  σ₀_memLinfty : MemLp M.σ₀ ⊤ (volume.restrict M.Ω)
  /-- (2.7) `σ₀ ≥ 0` almost everywhere in `Ω`. -/
  σ₀_nonneg : ∀ᵐ x ∂(volume.restrict M.Ω), 0 ≤ M.σ₀ x

end Model

/-! ### Fields, norms and the solution class -/

/-- **State of the model.** The triple `(φ, μ, σ)` of phase field, chemical potential and
nutrient, each a `CylField`. The linearized system uses the same type for its unknowns
`(ψ, η, ζ)`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), Theorem 2.1 and
(4.6)–(4.9). -/
structure State where
  /-- The phase field `φ`. -/
  φ : CylField
  /-- The chemical potential `μ`. -/
  μ : CylField
  /-- The nutrient `σ`. -/
  σ : CylField

/-- **Difference of fields.** `fieldSub w w'` has the value, the spatial derivative witnesses, the
time derivative and its spatial derivative witnesses of `w` minus those of `w'`.

Source: the differences in the estimate (2.17) and in the proof of Theorem 4.3 of G. Gilardi,
A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023). -/
def fieldSub (w w' : CylField) : CylField where
  val := w.val - w'.val
  dx := w.dx - w'.dx
  dt := w.dt - w'.dt
  dtdx := w.dtdx - w'.dtdx

/-- **Time-derivative field.** `dtField w` has value `w.dt` and spatial derivative witnesses
`w.dtdx`; its own time derivative witnesses are `0` and unused. With `CylField.NeumannOn` it states
the Neumann condition for `∂ₜw`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.8) (the factor
`H¹(0, T; W)`). -/
def dtField (w : CylField) : CylField where
  val := w.dt
  dx := w.dtdx
  dt := fun _ => 0
  dtdx := fun _ _ => 0

/-- **Value at time `t`.** For a field `w` with initial value `w₀`,
`timeTrace w w₀ t x = w₀(x) + ∫₀ᵗ ∂ₜw(s, x) ds` (interval integral in `s`). When
`w₀ ∈ L²(Ω)` and `CylField.HasTimeDeriv` holds, this is the representative of `w` that
`H¹(0, T; L²(Ω))` makes continuous in time, and `timeTrace w w₀ T` is the source's `w(T)`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.18) and (4.21)
(the values `φ(T)`, `σ(T)`). -/
noncomputable def timeTrace (w : CylField) (w₀ : E 2 → ℝ) (t : ℝ) (x : E 2) : ℝ :=
  w₀ x + ∫ s in (0 : ℝ)..t, w.dt (s, x)

/-- **`L²(Q)` bound.** `f ∈ L²(cyl Ω T)` and `‖f‖_{L²(cyl Ω T)} ≤ K`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.8)–(2.10) and
(2.15). -/
def L2Bound (Ω : Set (E 2)) (T : ℝ) (K : ℝ≥0∞) (f : ℝ × E 2 → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (cyl Ω T)) ∧ eLpNorm f 2 (volume.restrict (cyl Ω T)) ≤ K

/-- **`L^∞(0, T; L²(Ω))` bound.** `f` is a.e. strongly measurable on `cyl Ω T` and its
`L^∞(0, T; L²(Ω))` norm (`linfL2Norm`) is finite and at most `K`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.8) and (2.15). -/
def LinfL2Bound (Ω : Set (E 2)) (T : ℝ) (K : ℝ≥0∞) (f : ℝ × E 2 → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (cyl Ω T)) ∧ linfL2Norm Ω T f < ⊤ ∧
    linfL2Norm Ω T f ≤ K

/-- **Continuous into `V` with bound `K`.** For every multi-index `m` with `m₀ + m₁ ≤ 1` and every
`t ∈ [0, T]`, `x ↦ w.dx m (t, x)` lies in `L²(Ω)` with norm at most `K`, and
`‖w.dx m (s, ·) - w.dx m (t, ·)‖_{L²(Ω)} → 0` as `s → t` within `[0, T]`. This concerns only the
entries stored in `w.dx`. When these are the spatial weak derivatives of the values of `w`, which
this definition does not require, it is the form used here for `w ∈ C⁰([0, T]; V)` with
`‖w‖_{C⁰([0, T]; V)} ≤ K`, the norm taken as the maximum of these norms.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.10) and (2.15). -/
def ContinuousVBound (Ω : Set (E 2)) (T : ℝ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  ∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 → ∀ t ∈ Icc 0 T,
    MemLp (fun x => w.dx m (t, x)) 2 (volume.restrict Ω) ∧
      eLpNorm (fun x => w.dx m (t, x)) 2 (volume.restrict Ω) ≤ K ∧
      Filter.Tendsto (fun s => eLpNorm (fun x => w.dx m (s, x) - w.dx m (t, x)) 2
        (volume.restrict Ω)) (nhdsWithin t (Icc 0 T)) (nhds 0)

/-- **Class of the phase field, with bound `K`.** `w` has spatial weak derivatives up to order `3`,
each bounded by `K` in `L^∞(0, T; L²(Ω))`, and the Neumann condition (`L^∞(0, T; H³(Ω) ∩ W)`); a
time derivative with initial value `φ₀` whose spatial weak derivatives up to order `2` are bounded
by `K` in `L²(Q)`, with the Neumann condition for `∂ₜw` (`dtField`), and whose spatial derivatives
of order at most `2` of `w` itself are bounded by `K` in `L²(Q)` (`H¹(0, T; W)`); `∂ₜw` bounded by
`K` in `L^∞(0, T; L²(Ω))` (`W^{1,∞}(0, T; H)`); and the spatial derivatives of `∂ₜw` up to order
`1` in `L^∞(0, T; L²(Ω))`, with no bound (`W^{1,∞}(0, T; V)`). The bounds are those of the norm of
`φ` in (2.15), taken as the maximum of these norms; with `K = ⊤` the class is (2.8) without
`‖φ‖_∞ < 1`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.8) and (2.15). -/
def PhiClass (Ω : Set (E 2)) (T : ℝ) (φ₀ : E 2 → ℝ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  w.HasSpaceDerivs Ω T 3 ∧ w.SpaceLinfL2 Ω T 3 K ∧ w.NeumannOn Ω T ∧ w.SpaceLp Ω T 2 2 K ∧
    w.HasTimeDeriv Ω T φ₀ ∧ w.TimeSpaceL2 Ω T 2 K ∧ (dtField w).NeumannOn Ω T ∧
    LinfL2Bound Ω T K w.dt ∧ ∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 → LinfL2Bound Ω T ⊤ (w.dtdx m)

/-- **Class of the chemical potential, with bound `K`.** `w` has spatial weak derivatives up to
order `2`, each bounded by `K` in `L^∞(0, T; L²(Ω))`, and the Neumann condition
(`L^∞(0, T; W)`).

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.9) and (2.15). -/
def MuClass (Ω : Set (E 2)) (T : ℝ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  w.HasSpaceDerivs Ω T 2 ∧ w.SpaceLinfL2 Ω T 2 K ∧ w.NeumannOn Ω T

/-- **Class of the nutrient, with bound `K`.** `w` has a time derivative with initial value `σ₀`,
bounded by `K` in `L²(Q)` (`H¹(0, T; H)`); is continuous into `V` with bound `K`
(`ContinuousVBound`, `C⁰([0, T]; V)`); has spatial weak derivatives up to order `2`, each bounded
by `K` in `L²(Q)`, and the Neumann condition (`L²(0, T; W)`); and `w ∈ L^∞(Q)` with
`‖w‖_{L^∞(Q)} ≤ K`. The bounds are those of the norm of `σ` in (2.15), taken as the maximum of
these norms; with `K = ⊤` the class is (2.10) without `σ ≥ 0`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.10) and (2.15). -/
def SigmaClass (Ω : Set (E 2)) (T : ℝ) (σ₀ : E 2 → ℝ) (K : ℝ≥0∞) (w : CylField) : Prop :=
  w.HasTimeDeriv Ω T σ₀ ∧ L2Bound Ω T K w.dt ∧ ContinuousVBound Ω T K w ∧
    w.HasSpaceDerivs Ω T 2 ∧ w.SpaceLp Ω T 2 2 K ∧ w.NeumannOn Ω T ∧
    MemLp w.val ⊤ (volume.restrict (cyl Ω T)) ∧ eLpNorm w.val ⊤ (volume.restrict (cyl Ω T)) ≤ K

namespace Model

variable (M : Model)

/-- **Solution class, with bound `K`.** `S.φ`, `S.μ`, `S.σ` lie in `PhiClass` (initial value
`φ₀`), `MuClass` and `SigmaClass` (initial value `σ₀`) with bound `K`. With `K = ⊤` it is
membership in the regularity classes (2.8)–(2.10), without `‖φ‖_∞ < 1` and `σ ≥ 0`; with a finite
`K` it adds the bound of the stability estimate (2.15).

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), Theorem 2.1, (2.8)–(2.10)
and (2.15). -/
def StateClass (K : ℝ≥0∞) (S : State) : Prop :=
  PhiClass M.Ω M.T M.φ₀ K S.φ ∧ MuClass M.Ω M.T K S.μ ∧ SigmaClass M.Ω M.T M.σ₀ K S.σ

/-- **The variational equations.** For every `v ∈ V` with weak gradient `Dv` (`IsH1Pair`) and almost
every `t ∈ (0, T)`, with all integrals over `Ω`, `∇` the witnesses `dx (1,0)`, `dx (0,1)`
(`CylField.gradDot`), `∂ₜ` the witnesses `dt` and `F' = deriv F`:
* (2.11) `∫ ∂ₜφ v + ∫ ∇μ · ∇v + m ∫ φ v = ∫ γ(φ, σ) v`;
* (2.12) `τ ∫ ∂ₜφ v + ∫ ∇φ · ∇v + ∫ F'(φ) v - ∫ σ v = ∫ μ v`;
* (2.13) `∫ ∂ₜσ v + ∫ ∇σ · ∇v - ∫ σ ∇φ · ∇v = ∫ (σ - σ² + u) v`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.11)–(2.13). -/
def SolvesSystem (u : ℝ × E 2 → ℝ) (S : State) : Prop :=
  ∀ v Dv, IsH1Pair M.Ω v Dv → ∀ᵐ t ∂(volume.restrict (Ioo 0 M.T)),
    (∫ x in M.Ω, S.φ.dt (t, x) * v x) + (∫ x in M.Ω, S.μ.gradDot Dv t x) +
        M.m * (∫ x in M.Ω, S.φ.val (t, x) * v x) =
      (∫ x in M.Ω, M.γ (S.φ.val (t, x), S.σ.val (t, x)) * v x) ∧
    M.τ * (∫ x in M.Ω, S.φ.dt (t, x) * v x) + (∫ x in M.Ω, S.φ.gradDot Dv t x) +
        (∫ x in M.Ω, deriv M.F (S.φ.val (t, x)) * v x) - (∫ x in M.Ω, S.σ.val (t, x) * v x) =
      (∫ x in M.Ω, S.μ.val (t, x) * v x) ∧
    (∫ x in M.Ω, S.σ.dt (t, x) * v x) + (∫ x in M.Ω, S.σ.gradDot Dv t x) -
        (∫ x in M.Ω, S.σ.val (t, x) * S.φ.gradDot Dv t x) =
      (∫ x in M.Ω, (S.σ.val (t, x) - S.σ.val (t, x) ^ 2 + u (t, x)) * v x)

/-- **Solution for the control `u`.** `S` lies in the solution class (`StateClass ⊤`), with
`‖φ‖_{L^∞(Q)} < 1` and `σ ≥ 0` almost everywhere in `Q`, and solves the variational equations
(`SolvesSystem`); the initial conditions (2.14) are part of the class
(`CylField.HasTimeDeriv` with `φ₀` and `σ₀`).

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), Theorem 2.1,
(2.8)–(2.14). -/
def IsSolution (u : ℝ × E 2 → ℝ) (S : State) : Prop :=
  M.StateClass ⊤ S ∧ eLpNorm S.φ.val ⊤ (volume.restrict M.Q) < 1 ∧
    (∀ᵐ z ∂(volume.restrict M.Q), 0 ≤ S.σ.val z) ∧ M.SolvesSystem u S

end Model

/-- **Bound `c` on the continuous-dependence norms.** For two states `S₁`, `S₂`, with all
differences taken between the witnesses of `S₁` and `S₂` and `Q = cyl Ω T`:
* for `φ₁ - φ₂` (`H¹(0, T; H) ∩ L^∞(0, T; V) ∩ L²(0, T; W)`): the time derivatives have `L²(Q)`
  norm at most `c`, the spatial derivatives up to order `1` have `L^∞(0, T; L²(Ω))` norm at most
  `c`, and those up to order `2` have `L²(Q)` norm at most `c`;
* for `μ₁ - μ₂` (`L²(0, T; W)`): the spatial derivatives up to order `2` have `L²(Q)` norm at most
  `c`;
* for `σ₁ - σ₂` (`L^∞(0, T; H) ∩ L²(0, T; V)`): the order-`0` witness has `L^∞(0, T; L²(Ω))` norm
  at most `c`, and the spatial derivatives up to order `1` have `L²(Q)` norm at most `c`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), Theorem 2.2, (2.17). -/
def ContDepBound (Ω : Set (E 2)) (T : ℝ) (c : ℝ≥0∞) (S₁ S₂ : State) : Prop :=
  eLpNorm (S₁.φ.dt - S₂.φ.dt) 2 (volume.restrict (cyl Ω T)) ≤ c ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 → linfL2Norm Ω T (S₁.φ.dx m - S₂.φ.dx m) ≤ c) ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 2 →
      eLpNorm (S₁.φ.dx m - S₂.φ.dx m) 2 (volume.restrict (cyl Ω T)) ≤ c) ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 2 →
      eLpNorm (S₁.μ.dx m - S₂.μ.dx m) 2 (volume.restrict (cyl Ω T)) ≤ c) ∧
    linfL2Norm Ω T (S₁.σ.dx 0 - S₂.σ.dx 0) ≤ c ∧
    ∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 →
      eLpNorm (S₁.σ.dx m - S₂.σ.dx m) 2 (volume.restrict (cyl Ω T)) ≤ c

/-! ### The control problem -/

/-- **Cost data.** The weights `α₁, …, α₅` and the targets `φ_Q`, `σ_Q` on `Q` and `φ_Ω`, `σ_Ω` on
`Ω` of the cost (2.18) (the source's `φ^Q`, `ς^Q`, `φ^Ω`, `ς^Ω`). Their conditions are
`CostData.Assumptions`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.18)–(2.20). -/
structure CostData where
  /-- The weight `α₁` of the tracking term of `φ` on `Q`. -/
  α₁ : ℝ
  /-- The weight `α₂` of the final-time term of `φ`. -/
  α₂ : ℝ
  /-- The weight `α₃` of the tracking term of `σ` on `Q`. -/
  α₃ : ℝ
  /-- The weight `α₄` of the final-time term of `σ`. -/
  α₄ : ℝ
  /-- The weight `α₅` of the control. -/
  α₅ : ℝ
  /-- The target `φ_Q` on `Q`. -/
  φQ : ℝ × E 2 → ℝ
  /-- The target `φ_Ω` at the final time. -/
  φΩ : E 2 → ℝ
  /-- The target `σ_Q` on `Q`. -/
  σQ : ℝ × E 2 → ℝ
  /-- The target `σ_Ω` at the final time. -/
  σΩ : E 2 → ℝ

/-- **Hypotheses on the cost data.** (2.19) `α₁, …, α₅ ≥ 0`; (2.20) `φ_Q, σ_Q ∈ L²(Q)` and
`φ_Ω, σ_Ω ∈ L²(Ω)`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.19)–(2.20). -/
structure CostData.Assumptions (M : Model) (c : CostData) : Prop where
  /-- (2.19) `α₁ ≥ 0`. -/
  α₁_nonneg : 0 ≤ c.α₁
  /-- (2.19) `α₂ ≥ 0`. -/
  α₂_nonneg : 0 ≤ c.α₂
  /-- (2.19) `α₃ ≥ 0`. -/
  α₃_nonneg : 0 ≤ c.α₃
  /-- (2.19) `α₄ ≥ 0`. -/
  α₄_nonneg : 0 ≤ c.α₄
  /-- (2.19) `α₅ ≥ 0`. -/
  α₅_nonneg : 0 ≤ c.α₅
  /-- (2.20) `φ_Q ∈ L²(Q)`. -/
  φQ_memLp : MemLp c.φQ 2 (volume.restrict M.Q)
  /-- (2.20) `σ_Q ∈ L²(Q)`. -/
  σQ_memLp : MemLp c.σQ 2 (volume.restrict M.Q)
  /-- (2.20) `φ_Ω ∈ L²(Ω)`. -/
  φΩ_memLp : MemLp c.φΩ 2 (volume.restrict M.Ω)
  /-- (2.20) `σ_Ω ∈ L²(Ω)`. -/
  σΩ_memLp : MemLp c.σΩ 2 (volume.restrict M.Ω)

/-- **Box of control bounds.** The lower and upper bounds `u_min`, `u_max` of the admissible
controls. Their conditions are `ControlBox.Assumptions`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.21)–(2.22). -/
structure ControlBox where
  /-- The lower bound `u_min`. -/
  umin : ℝ × E 2 → ℝ
  /-- The upper bound `u_max`. -/
  umax : ℝ × E 2 → ℝ

/-- **Hypotheses on the control box.** (2.22) `u_min, u_max ∈ L^∞(Q)` and `u_min ≤ u_max` almost
everywhere in `Q`; and `0 ≤ u_min` almost everywhere in `Q`, so that every admissible control is a
nonnegative supply. Without the last condition a control can drive the nutrient below zero: for zero
initial nutrient and `u = -1` no solution with `σ ≥ 0` exists.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.22). -/
structure ControlBox.Assumptions (M : Model) (B : ControlBox) : Prop where
  /-- `u_min ∈ L^∞(Q)`. -/
  umin_memLp : MemLp B.umin ⊤ (volume.restrict M.Q)
  /-- `u_max ∈ L^∞(Q)`. -/
  umax_memLp : MemLp B.umax ⊤ (volume.restrict M.Q)
  /-- `0 ≤ u_min` almost everywhere in `Q`. -/
  umin_nonneg : ∀ᵐ z ∂(volume.restrict M.Q), 0 ≤ B.umin z
  /-- `u_min ≤ u_max` almost everywhere in `Q`. -/
  le : ∀ᵐ z ∂(volume.restrict M.Q), B.umin z ≤ B.umax z

namespace Model

variable (M : Model)

/-- **Cost functional.** For the control `u` and the state `S = (φ, μ, σ)`,
`J(u; φ, σ) = α₁/2 ∫_Q (φ - φ_Q)² + α₂/2 ∫_Ω (φ(T) - φ_Ω)² + α₃/2 ∫_Q (σ - σ_Q)²
  + α₄/2 ∫_Ω (σ(T) - σ_Ω)² + α₅/2 ∫_Q u²`,
with `φ(T)` and `σ(T)` the values at time `T` (`timeTrace` with the initial data `φ₀`, `σ₀`).

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.18). -/
noncomputable def cost (c : CostData) (u : ℝ × E 2 → ℝ) (S : State) : ℝ :=
  c.α₁ / 2 * (∫ z in M.Q, (S.φ.val z - c.φQ z) ^ 2) +
    c.α₂ / 2 * (∫ x in M.Ω, (timeTrace S.φ M.φ₀ M.T x - c.φΩ x) ^ 2) +
    c.α₃ / 2 * (∫ z in M.Q, (S.σ.val z - c.σQ z) ^ 2) +
    c.α₄ / 2 * (∫ x in M.Ω, (timeTrace S.σ M.σ₀ M.T x - c.σΩ x) ^ 2) +
    c.α₅ / 2 * ∫ z in M.Q, u z ^ 2

/-- **Admissible controls.** `U_ad`, the controls `u ∈ L^∞(Q)` with `u_min ≤ u ≤ u_max` almost
everywhere in `Q`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.21). -/
def admissibleControls (B : ControlBox) : Set (ℝ × E 2 → ℝ) :=
  {u | MemLp u ⊤ (volume.restrict M.Q) ∧
    ∀ᵐ z ∂(volume.restrict M.Q), B.umin z ≤ u z ∧ u z ≤ B.umax z}

/-- **Optimal control.** The control `u` with state `S` is optimal for the cost data `c` over the
box `B` when `J(u; S) ≤ J(v; S')` for every `v ∈ U_ad` and every solution `S'` for `v`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (2.23). -/
def IsOptimal (c : CostData) (B : ControlBox) (u : ℝ × E 2 → ℝ) (S : State) : Prop :=
  ∀ v ∈ M.admissibleControls B, ∀ S', M.IsSolution v S' → M.cost c u S ≤ M.cost c v S'

/-- **Open control ball `U_R`.** With `R = max(‖u_min‖_{L^∞(Q)}, ‖u_max‖_{L^∞(Q)}) + 1`, the
controls `u ∈ L^∞(Q)` with `‖u‖_{L^∞(Q)} < R`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (4.2). -/
def controlBall (B : ControlBox) : Set (ℝ × E 2 → ℝ) :=
  {u | MemLp u ⊤ (volume.restrict M.Q) ∧
    eLpNorm u ⊤ (volume.restrict M.Q) <
      max (eLpNorm B.umin ⊤ (volume.restrict M.Q)) (eLpNorm B.umax ⊤ (volume.restrict M.Q)) + 1}

end Model

/-! ### The linearized system and the space `𝒴` -/

/-- **Gradient pairing with a test function.** For a field `w` and `ψ : ℝ × ℝ² → ℝ`,
`gradDotTest w ψ (t, x) = w.dx (1,0) (t, x) · ∂₀ψ(t, x) + w.dx (0,1) (t, x) · ∂₁ψ(t, x)`, that is
`∇w · ∇ψ` with the spatial derivatives `spaceDeriv`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (4.8), (4.23) and
(4.25). -/
noncomputable def gradDotTest (w : CylField) (ψ : ℝ × E 2 → ℝ) (z : ℝ × E 2) : ℝ :=
  w.dx ![1, 0] z * spaceDeriv 0 ψ z + w.dx ![0, 1] z * spaceDeriv 1 ψ z

/-- **Gradient pairing of two fields.** `fieldGradDot w w' z = ∇w(z) · ∇w'(z)`, with the witnesses
`dx (1,0)`, `dx (0,1)`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (4.25). -/
def fieldGradDot (w w' : CylField) (z : ℝ × E 2) : ℝ :=
  w.dx ![1, 0] z * w'.dx ![1, 0] z + w.dx ![0, 1] z * w'.dx ![0, 1] z

/-- **Bound `c` on a time derivative in `L²(0, T; V*)`.** For every space–time test function `ψ`
with `tsupport ψ ⊆ (0, T) × ℝ²`, whose support may meet `(0, T) × ∂Ω`,
`|∫_{cyl Ω T} w ∂ₜψ| ≤ c ‖ψ‖_{L²(0, T; V)}` (`timeDeriv`, `testNormH1`). It is the form used here
for `‖∂ₜw‖_{L²(0, T; V*)} ≤ c`, with `∂ₜw` the distributional time derivative.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (4.1) and (4.22) (the
space `H¹(0, T; V*)`). -/
def TimeDerivDualBound (Ω : Set (E 2)) (T : ℝ) (c : ℝ≥0∞) (w : ℝ × E 2 → ℝ) : Prop :=
  ∀ ψ, IsSpaceTimeTestFunctionOn (Ioo 0 T ×ˢ univ) ψ →
    ENNReal.ofReal |∫ z in cyl Ω T, w z * timeDeriv ψ z| ≤ c * testNormH1 Ω T ψ

/-- **Bound `c` on the candidate entries of a triple for `𝒴 = 𝒴₁ × 𝒴₂ × 𝒴₃`.** For fields `ψ`,
`η`, `ζ` and `Q = cyl Ω T`, the bounds below are on the derivative entries stored in the fields.
They bound the norms of the spaces named with them only for fields that have the stated regularity
and whose entries are the weak derivatives of their values, which this definition does not require:
* `ψ ∈ 𝒴₁ = H¹(0, T; H) ∩ L^∞(0, T; V)`: `‖∂ₜψ‖_{L²(Q)} ≤ c` and the spatial derivatives up to
  order `1` have `L^∞(0, T; L²(Ω))` norm at most `c` (which bounds `‖ψ‖_{L²(Q)}` by `√T c`);
* `η ∈ 𝒴₂ = L²(0, T; V)`: the spatial derivatives up to order `1` have `L²(Q)` norm at most `c`;
* `ζ ∈ 𝒴₃ = H¹(0, T; V*) ∩ L^∞(0, T; H) ∩ L²(0, T; V)`: `‖∂ₜζ‖_{L²(0, T; V*)} ≤ c`
  (`TimeDerivDualBound`), the order-`0` witness has `L^∞(0, T; L²(Ω))` norm at most `c` (which
  bounds `‖ζ‖_{L²(0, T; V*)}` by `√T c`), and the spatial derivatives up to order `1` have `L²(Q)`
  norm at most `c`.
For such fields the norm of `𝒴` is taken as the maximum of these norms.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (4.1). -/
def YBound (Ω : Set (E 2)) (T : ℝ) (c : ℝ≥0∞) (ψ η ζ : CylField) : Prop :=
  eLpNorm ψ.dt 2 (volume.restrict (cyl Ω T)) ≤ c ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 → linfL2Norm Ω T (ψ.dx m) ≤ c) ∧
    (∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 → eLpNorm (η.dx m) 2 (volume.restrict (cyl Ω T)) ≤ c) ∧
    TimeDerivDualBound Ω T c ζ.val ∧ linfL2Norm Ω T (ζ.dx 0) ≤ c ∧
    ∀ m : Fin 2 → ℕ, m 0 + m 1 ≤ 1 → eLpNorm (ζ.dx m) 2 (volume.restrict (cyl Ω T)) ≤ c

namespace Model

variable (M : Model)

/-- **First coefficient of the linearization.** `λ₁ = γ_φ(φ, σ)`, the partial derivative of `γ` in
its first argument at the values of the state `S`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (4.5) and (4.20). -/
noncomputable def lam₁ (S : State) (z : ℝ × E 2) : ℝ :=
  fderiv ℝ M.γ (S.φ.val z, S.σ.val z) (1, 0)

/-- **Second coefficient of the linearization.** `λ₂ = γ_σ(φ, σ)`, the partial derivative of `γ` in
its second argument at the values of the state `S`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (4.5) and (4.20). -/
noncomputable def lam₂ (S : State) (z : ℝ × E 2) : ℝ :=
  fderiv ℝ M.γ (S.φ.val z, S.σ.val z) (0, 1)

/-- **Third coefficient of the linearization.** `λ = F''(φ)` at the values of the state `S`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (4.5) and (4.20). -/
noncomputable def lam (S : State) (z : ℝ × E 2) : ℝ := iteratedDeriv 2 M.F (S.φ.val z)

/-- **Linearized system.** `L = (ψ, η, ζ)` solves the linearized system at the state
`S = (φ, μ, σ)` in the direction `h` if:
* `L ∈ 𝒴`: `ψ` has spatial weak derivatives up to order `1` in `L^∞(0, T; L²(Ω))` and a time
  derivative in `L²(Q)` with `ψ(0) = 0`; `η` and `ζ` have spatial weak derivatives up to order `1`
  in `L²(Q)`; `ζ ∈ L^∞(0, T; L²(Ω))`; and `∂ₜζ ∈ L²(0, T; V*)` (`TimeDerivDualBound` with a finite
  constant);
* (4.6) and (4.7): for every `v ∈ V` with weak gradient `Dv` and almost every `t ∈ (0, T)`, with
  integrals over `Ω` and `λ₁, λ₂, λ` the coefficients `lam₁`, `lam₂`, `lam` at `S`,
  `∫ ∂ₜψ v + ∫ ∇η · ∇v + m ∫ ψ v = ∫ (λ₁ ψ + λ₂ ζ) v` and
  `τ ∫ ∂ₜψ v + ∫ ∇ψ · ∇v + ∫ (λ ψ - ζ) v = ∫ η v`;
* (4.8) with `ζ(0) = 0` of (4.9): for every space–time test function `ϑ` with
  `tsupport ϑ ⊆ (-∞, T) × ℝ²`,
  `-∫_Q ζ ∂ₜϑ + ∫_Q ∇ζ · ∇ϑ - ∫_Q (ζ ∇φ · ∇ϑ + σ ∇ψ · ∇ϑ) = ∫_Q (ζ - 2σζ + h) ϑ`.
This weak form is (4.8)–(4.9) integrated by parts in time.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (4.1), and the
linearized system (4.6)–(4.9) with the coefficients (4.5). -/
def IsLinearizedSolution (S : State) (h : ℝ × E 2 → ℝ) (L : State) : Prop :=
  L.φ.HasSpaceDerivs M.Ω M.T 1 ∧ L.φ.SpaceLinfL2 M.Ω M.T 1 ⊤ ∧ L.φ.HasTimeDeriv M.Ω M.T 0 ∧
    L.μ.HasSpaceDerivs M.Ω M.T 1 ∧ L.μ.SpaceLp M.Ω M.T 2 1 ⊤ ∧
    L.σ.HasSpaceDerivs M.Ω M.T 1 ∧ L.σ.SpaceLp M.Ω M.T 2 1 ⊤ ∧ L.σ.SpaceLinfL2 M.Ω M.T 0 ⊤ ∧
    (∃ c : ℝ≥0∞, c < ⊤ ∧ TimeDerivDualBound M.Ω M.T c L.σ.val) ∧
    (∀ v Dv, IsH1Pair M.Ω v Dv → ∀ᵐ t ∂(volume.restrict (Ioo 0 M.T)),
      (∫ x in M.Ω, L.φ.dt (t, x) * v x) + (∫ x in M.Ω, L.μ.gradDot Dv t x) +
          M.m * (∫ x in M.Ω, L.φ.val (t, x) * v x) =
        (∫ x in M.Ω, (M.lam₁ S (t, x) * L.φ.val (t, x) + M.lam₂ S (t, x) * L.σ.val (t, x)) *
          v x) ∧
      M.τ * (∫ x in M.Ω, L.φ.dt (t, x) * v x) + (∫ x in M.Ω, L.φ.gradDot Dv t x) +
          (∫ x in M.Ω, (M.lam S (t, x) * L.φ.val (t, x) - L.σ.val (t, x)) * v x) =
        (∫ x in M.Ω, L.μ.val (t, x) * v x)) ∧
    ∀ ϑ, IsSpaceTimeTestFunctionOn (Iio M.T ×ˢ univ) ϑ →
      -(∫ z in M.Q, L.σ.val z * timeDeriv ϑ z) + (∫ z in M.Q, gradDotTest L.σ ϑ z) -
          (∫ z in M.Q, (L.σ.val z * gradDotTest S.φ ϑ z + S.σ.val z * gradDotTest L.φ ϑ z)) =
        (∫ z in M.Q, (L.σ.val z - 2 * S.σ.val z * L.σ.val z + h z) * ϑ z)

end Model

/-! ### The adjoint problem -/

/-- **Adjoint state.** The triple `(p, q, r)` of the adjoint problem, each a `CylField`; the time
derivative witnesses are unused, since the adjoint problem has time derivatives only in
`L²(0, T; V*)`.

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), (4.22)–(4.26). -/
structure Adjoint where
  /-- The first adjoint variable `p`. -/
  p : CylField
  /-- The second adjoint variable `q`. -/
  q : CylField
  /-- The third adjoint variable `r`. -/
  r : CylField

namespace Model

variable (M : Model)

/-- **Adjoint problem.** For cost data `c` and a state `S = (φ*, μ*, σ*)`, `A = (p, q, r)` solves
the adjoint problem if:
* (4.22): `p, q` have spatial weak derivatives up to order `1` in `L²(Q)` (`L²(0, T; V)`);
  `∂ₜ(p + τ q) ∈ L²(0, T; V*)`; `r` has spatial weak derivatives up to order `1` in `L²(Q)`,
  `r ∈ L^∞(0, T; L²(Ω))` and `∂ₜr ∈ L²(0, T; V*)` (`TimeDerivDualBound` with finite constants);
* (4.23) with `(p + τ q)(T) = g₃`: for every space–time test function `ϑ` with
  `tsupport ϑ ⊆ (0, ∞) × ℝ²`,
  `∫_Q (p + τ q) ∂ₜϑ + ∫_Q ∇q · ∇ϑ + ∫_Q ((m - λ₁) p + λ q) ϑ - ∫_Q σ* ∇r · ∇ϑ
    = ∫_Q g₁ ϑ + ∫_Ω g₃ ϑ(T, ·)`;
* (4.24): for every `v ∈ V` and almost every `t ∈ (0, T)`, `∫_Ω ∇p · ∇v = ∫_Ω q v`;
* (4.25) with `r(T) = g₄`: for every such `ϑ`,
  `∫_Q r ∂ₜϑ + ∫_Q ∇r · ∇ϑ + ∫_Q (-λ₂ p - q + (2σ* - 1) r) ϑ - ∫_Q (∇φ* · ∇r) ϑ
    = ∫_Q g₂ ϑ + ∫_Ω g₄ ϑ(T, ·)`;

with `λ₁, λ₂, λ` the coefficients `lam₁`, `lam₂`, `lam` at `S`, `g₁ = α₁ (φ* - φ_Q)`,
`g₂ = α₃ (σ* - σ_Q)`, `g₃ = α₂ (φ*(T) - φ_Ω)` and `g₄ = α₄ (σ*(T) - σ_Ω)`. The two weak forms are
(4.23), (4.25) and (4.26) integrated by parts in time. The source's (4.21) prints
`g₂ = α₂ (σ* - ς^Q)` and `g₃ = α₃ (φ*(T) - φ^Ω)`, while its cost (2.18) and its condition (4.19)
give `α₂` to `φ(T)` and `α₃` to `σ`; the weights here follow (2.18) and (4.19).

Source: G. Gilardi, A. Signori and J. Sprekels, arXiv:2309.09052v1 (2023), the adjoint problem
(4.22)–(4.26) with the coefficients (4.20) and the data (4.21), the weights of (2.18) and (4.19),
and Theorem 4.4. -/
def IsAdjointSolution (c : CostData) (S : State) (A : Adjoint) : Prop :=
  A.p.HasSpaceDerivs M.Ω M.T 1 ∧ A.p.SpaceLp M.Ω M.T 2 1 ⊤ ∧
    A.q.HasSpaceDerivs M.Ω M.T 1 ∧ A.q.SpaceLp M.Ω M.T 2 1 ⊤ ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ TimeDerivDualBound M.Ω M.T C (fun z => A.p.val z + M.τ * A.q.val z)) ∧
    A.r.HasSpaceDerivs M.Ω M.T 1 ∧ A.r.SpaceLp M.Ω M.T 2 1 ⊤ ∧ A.r.SpaceLinfL2 M.Ω M.T 0 ⊤ ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ TimeDerivDualBound M.Ω M.T C A.r.val) ∧
    (∀ ϑ, IsSpaceTimeTestFunctionOn (Ioi 0 ×ˢ univ) ϑ →
      (∫ z in M.Q, (A.p.val z + M.τ * A.q.val z) * timeDeriv ϑ z) +
          (∫ z in M.Q, gradDotTest A.q ϑ z) +
          (∫ z in M.Q, ((M.m - M.lam₁ S z) * A.p.val z + M.lam S z * A.q.val z) * ϑ z) -
          (∫ z in M.Q, S.σ.val z * gradDotTest A.r ϑ z) =
        c.α₁ * (∫ z in M.Q, (S.φ.val z - c.φQ z) * ϑ z) +
          c.α₂ * ∫ x in M.Ω, (timeTrace S.φ M.φ₀ M.T x - c.φΩ x) * ϑ (M.T, x)) ∧
    (∀ v Dv, IsH1Pair M.Ω v Dv → ∀ᵐ t ∂(volume.restrict (Ioo 0 M.T)),
      (∫ x in M.Ω, A.p.gradDot Dv t x) = ∫ x in M.Ω, A.q.val (t, x) * v x) ∧
    ∀ ϑ, IsSpaceTimeTestFunctionOn (Ioi 0 ×ˢ univ) ϑ →
      (∫ z in M.Q, A.r.val z * timeDeriv ϑ z) + (∫ z in M.Q, gradDotTest A.r ϑ z) +
          (∫ z in M.Q, (-(M.lam₂ S z * A.p.val z) - A.q.val z +
            (2 * S.σ.val z - 1) * A.r.val z) * ϑ z) -
          (∫ z in M.Q, fieldGradDot S.φ A.r z * ϑ z) =
        c.α₃ * (∫ z in M.Q, (S.σ.val z - c.σQ z) * ϑ z) +
          c.α₄ * ∫ x in M.Ω, (timeTrace S.σ M.σ₀ M.T x - c.σΩ x) * ϑ (M.T, x)

end Model

end Domains.Biology.CancerGenomics.ViscousCHKSNutrientControl
