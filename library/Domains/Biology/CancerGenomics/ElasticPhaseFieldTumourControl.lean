/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-!
# Sparse optimal drug schedules in an elastic phase-field tumour model

The optimal control problem of Garcke, Lam and Signori for a Cahn–Hilliard tumour model coupled to
quasi-static linear elasticity and a nutrient equation. On a bounded domain `Ω ⊆ ℝᵈ` with
boundary `∂Ω` split into a clamped part `Γ_D` and a traction part `Γ_N`, and on
`Q = (0, T) × Ω` (time first), the state `(φ, μ, σ, u)` (phase field, chemical potential,
nutrient, displacement) solves
`φ_t = Δμ + U`, `μ = -Δφ + Ψ'(φ) - χσ - 𝒲 : ℰ*`, `βσ_t = Δσ + S`, `0 = div 𝒲`, with
`𝒲 = 𝒞(ℰ(u) - ℰ̄ - φℰ*)`, `U = λ_p σ f(φ) g(𝒲) - (λ_a + w₂(t)) k(φ)`,
`S = -h(φ)(λ_c σ - w₃(t)) + B(σ_c - σ)`, no-flux conditions for `φ` and `μ`, the Robin condition
`∂_n σ + κ(σ - w₁) = 0` on `Σ = (0, T) × ∂Ω`, `u = 0` on `Γ_D` and the traction `𝒲 n = g` on
`Γ_N`. The controls are a boundary nutrient supply `w₁` and two drug schedules `w₂`, `w₃`.

Contents: the weak formulations of the state and adjoint systems, the cost functional, the
admissible controls, the hypotheses (A1)–(A8), and the pointwise step of the sparsity argument
(`eq_zero_iff_of_vi`, `eq_zero_iff_of_vi'`).

## Conventions

* Space-time functions are curried, `ℝ → ℝᵈ → ℝ` (time first); `Q`-integrals are taken for the
  Lebesgue measure on `ℝ × ℝᵈ` restricted to `(0, T) ×ˢ Ω` (`cylMeasure`), and `Σ`-integrals for
  the product of Lebesgue measure on `(0, T)` with the normalized `(d - 1)`-dimensional Hausdorff
  measure on `∂Ω` (`surfaceMeasure`, `lateralMeasure`).
* Weak derivatives are carried as explicit witnesses whose `L²` membership is required, so a
  non-integrable function cannot pass a weak-derivative identity through Lean's convention that a
  non-integrable integral is `0`.
* Boundary values are traces: `γ ∈ L²(∂Ω)` is a trace of `v ∈ H¹(Ω)` when smooth compactly
  supported functions converge to `v` in `H¹(Ω)` and to `γ` in `L²(∂Ω)` (`IsTrace`).
* The equations are tested against products `θ(t) ζ(x)` with `θ ∈ C_c^∞((0, T))` and `ζ` in the
  spatial test space, with the time derivative moved onto `θ`; initial and terminal values are
  values of the `L²(Ω)`-continuous solution (`IsContL2`).
* Second-order tensors are `Fin d → Fin d → ℝ`, fourth-order tensors
  `Fin d → Fin d → Fin d → Fin d → ℝ`; `A : B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ` and `(𝒞A)ᵢⱼ = ∑ₖₗ 𝒞ᵢⱼₖₗ Aₖₗ`.

## References

* H. Garcke, K. F. Lam and A. Signori, "Sparse optimal control of a phase field tumour model with
  mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580,
  <https://doi.org/10.1137/20M1372093>. Locators refer to the preprint arXiv:2010.03767v1: the
  state system (1.1) and cost (1.4) of Section 1, assumptions (A1)–(A8) and admissible sets (2.2)
  of Section 2, the weak formulation (2.3) of Theorem 1, the optimality conditions (4.1)–(4.2) of
  Theorem 3, the adjoint system (4.15) and its weak form (4.16) in Theorem 6, the non-negative
  admissible sets (5.1) and Theorem 7 with its proof in Section 5.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS (2010), §5.2.1–5.2.2 (weak derivatives
  and Sobolev spaces) and §5.5, Theorem 1 (the trace operator as the continuous extension of
  restriction to the boundary).
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  CRC Press (2015), Section 2.1, Definition 2.1 (normalized Hausdorff measure).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)

@[expose] public section

namespace Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl

variable {d : ℕ}

/-! ### Tensors -/

/-- **Second-order tensors.** Real `d × d` arrays `A i j`, with the supremum norm of the product
space.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 1
(the strain `ℰ(u)` and the tensors `ℰ̄`, `ℰ*`). -/
abbrev Tensor2 (d : ℕ) := Fin d → Fin d → ℝ

/-- **Fourth-order tensors.** Real arrays `𝒞 i j k l` with four indices in `Fin d`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 1
(the elasticity tensor `𝒞`). -/
abbrev Tensor4 (d : ℕ) := Fin d → Fin d → Fin d → Fin d → ℝ

/-- **Double contraction.** `A : B = ∑ᵢ ∑ⱼ Aᵢⱼ Bᵢⱼ`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 1
(the elastic energy `𝒲` and the contraction `:`). -/
def contract (A B : Tensor2 d) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- **Squared Frobenius norm.** `|A|² = A : A = ∑ᵢⱼ Aᵢⱼ²`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (1.2), with
`|A|` the Frobenius norm, and (1.4). -/
def frobSq (A : Tensor2 d) : ℝ := contract A A

/-- **Action of a fourth-order tensor.** `(𝒞A)ᵢⱼ = ∑ₖ ∑ₗ 𝒞ᵢⱼₖₗ Aₖₗ`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 1
(the elastic energy `𝒲`). -/
def apply4 (C : Tensor4 d) (A : Tensor2 d) : Tensor2 d := fun i j => ∑ k, ∑ l, C i j k l * A k l

/-- **Symmetric second-order tensor.** `Aᵢⱼ = Aⱼᵢ` for all `i, j`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (A1). -/
def IsSymm2 (A : Tensor2 d) : Prop := ∀ i j, A i j = A j i

/-- **Tensor derivative of a scalar function of a tensor.** For `g : ℝ^{d×d} → ℝ`,
`g'(A)ᵢⱼ = ∂g/∂Aᵢⱼ (A) = Dg(A)(Eᵢⱼ)`, the Fréchet derivative applied to the matrix unit `Eᵢⱼ`
(`0` where `g` is not differentiable).

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section
2.2, the tensor derivative `g'(A)` after (A8). -/
noncomputable def tensorDeriv (g : Tensor2 d → ℝ) (A : Tensor2 d) : Tensor2 d :=
  fun i j => fderiv ℝ g A (Pi.single i (Pi.single j (1 : ℝ)))

/-! ### Measures on the cylinder and its lateral boundary -/

/-- **Surface measure.** The normalized `(d - 1)`-dimensional Hausdorff measure
`𝓗^{d-1} = ω_{d-1} 2^{-(d-1)} μH[d - 1]`, with `ω_s = π^{s/2} / Γ(s/2 + 1)`, restricted to the
boundary `∂Ω` (`frontier Ω`); `μH[s]` is Mathlib's Hausdorff measure, the limit of
`∑ (diam Cⱼ)^s` over fine covers.

Source: L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
CRC Press (2015), Section 2.1, Definition 2.1; H. Garcke, K. F. Lam, A. Signori, "Sparse optimal
control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021),
1555–1580 (arXiv:2010.03767v1), Section 2.1 (the inner product of `L²(Γ)`). -/
noncomputable def surfaceMeasure (Ω : Set (E d)) : Measure (E d) :=
  ENNReal.ofReal (Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) - 1) / 2 + 1) /
      2 ^ ((d : ℝ) - 1)) •
    (Measure.hausdorffMeasure ((d : ℝ) - 1)).restrict (frontier Ω)

/-- **Lebesgue measure on the cylinder** `Q = (0, T) × Ω`: the Lebesgue measure of `ℝ × ℝᵈ`
restricted to `Ioo 0 T ×ˢ Ω`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1),
(1.1), `Q := Ω × (0, T)`. -/
noncomputable def cylMeasure (T : ℝ) (Ω : Set (E d)) : Measure (ℝ × E d) :=
  volume.restrict (Ioo 0 T ×ˢ Ω)

/-- **Measure on the lateral boundary** `Σ = (0, T) × ∂Ω`: the product of Lebesgue measure on
`(0, T)` with `surfaceMeasure Ω`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1),
(1.1), `Σ := Γ × (0, T)`, and (2.2). -/
noncomputable def lateralMeasure (T : ℝ) (Ω : Set (E d)) : Measure (ℝ × E d) :=
  (volume.restrict (Ioo 0 T)).prod (surfaceMeasure Ω)

/-! ### Spatial function classes -/

/-- **`H¹(Ω)` with a weak gradient.** `v ∈ L²(Ω)` and `Dv i ∈ L²(Ω)` is the weak partial derivative
`∂ᵢ v` on `Ω` for every `i`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society
(2010), §5.2.1–5.2.2 (weak derivatives and the Sobolev spaces `W^{k,p}`). -/
def IsH1 (Ω : Set (E d)) (v : E d → ℝ) (Dv : Fin d → E d → ℝ) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧
    ∀ i, MemLp (Dv i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (Dv i)

/-- **Boundary trace.** `γ` is a trace of `v` (with weak gradient `Dv`) on `∂Ω` when
`γ ∈ L²(∂Ω)` for `surfaceMeasure Ω` and some sequence of smooth compactly supported functions
`φₖ : ℝᵈ → ℝ` satisfies `φₖ → v` and `∂ᵢφₖ → Dv i` in
`L²(Ω)` and `φₖ → γ` in `L²(∂Ω)` for `surfaceMeasure Ω`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society
(2010), §5.5, Theorem 1 (trace theorem). -/
def IsTrace (Ω : Set (E d)) (v : E d → ℝ) (Dv : Fin d → E d → ℝ) (γ : E d → ℝ) : Prop :=
  MemLp γ 2 (surfaceMeasure Ω) ∧
  ∃ φ : ℕ → E d → ℝ, (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k)) ∧
    Tendsto (fun k => eLpNorm (φ k - v) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - Dv i) 2 (volume.restrict Ω)) atTop
      (𝓝 0)) ∧
    Tendsto (fun k => eLpNorm (φ k - γ) 2 (surfaceMeasure Ω)) atTop (𝓝 0)

/-- **Weak homogeneous Neumann condition.** For `v ∈ H²(Ω)` with weak gradient `Dv` and weak
Hessian `D2v`, `∂_n v = 0` on `∂Ω` in the sense of Green's formula:
`∫_Ω (Δv) ψ + ∇v · ∇ψ = 0` for every smooth compactly supported `ψ : ℝᵈ → ℝ`, where
`Δv = ∑ᵢ D2v i i`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 2.1
(the space `H²_n(Ω)`). -/
def IsNeumannZero (Ω : Set (E d)) (Dv : Fin d → E d → ℝ) (D2v : Fin d → Fin d → E d → ℝ) :
    Prop :=
  ∀ ψ : E d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ x in Ω, ((∑ i, D2v i i x) * ψ x + ∑ i, Dv i x * partialDeriv i ψ x) = 0

/-- **The space `H²_n(Ω)`.** `v ∈ H¹(Ω)` with weak gradient `Dv`, each `Dv i ∈ H¹(Ω)` with weak
gradient `D2v i`, and `∂_n v = 0` on `∂Ω` (`IsNeumannZero`).

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 2.1
(the space `H²_n(Ω)`). -/
def IsH2N (Ω : Set (E d)) (v : E d → ℝ) (Dv : Fin d → E d → ℝ)
    (D2v : Fin d → Fin d → E d → ℝ) : Prop :=
  IsH1 Ω v Dv ∧ (∀ i, IsH1 Ω (Dv i) (D2v i)) ∧ IsNeumannZero Ω Dv D2v

/-- **The displacement space `X(Ω)`.** A vector field `η = (η i)` with components in `H¹(Ω)`
(weak gradients `Dη i j = ∂ⱼ ηᵢ`), boundary traces `ηΓ i`, and `ηΓ = 0` almost everywhere on
`Γ_D` for `surfaceMeasure Ω`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 2.1
(the space `X(Ω)`). -/
def IsX (Ω ΓD : Set (E d)) (η : Fin d → E d → ℝ) (Dη : Fin d → Fin d → E d → ℝ)
    (ηΓ : Fin d → E d → ℝ) : Prop :=
  ∀ i, IsH1 Ω (η i) (Dη i) ∧ IsTrace Ω (η i) (Dη i) (ηΓ i) ∧
    ∀ᵐ x ∂(surfaceMeasure Ω).restrict ΓD, ηΓ i x = 0

/-! ### Space-time function classes -/

/-- **Test functions in time.** `θ : ℝ → ℝ` smooth with compact support inside `(0, T)`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society
(2010), §5.9.2 (weak time derivatives against `C_c^∞((0, T))`). -/
def IsTimeTest (T : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo 0 T

/-- **The space `L²(0, T; H¹(Ω))`.** `v` and the gradient witnesses `Dv i` are in `L²(Q)`, and for
almost every `t ∈ (0, T)`, `Dv i t` is the weak partial derivative `∂ᵢ (v t)` on `Ω`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society
(2010), §5.9.2 (the spaces `Lᵖ(0, T; X)`); H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control
of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021),
1555–1580 (arXiv:2010.03767v1), Theorem 1. -/
def IsL2H1 (T : ℝ) (Ω : Set (E d)) (v : ℝ → E d → ℝ) (Dv : Fin d → ℝ → E d → ℝ) : Prop :=
  MemLp (Function.uncurry v) 2 (cylMeasure T Ω) ∧
    (∀ i, MemLp (Function.uncurry (Dv i)) 2 (cylMeasure T Ω)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i, IsWeakPartialDerivOn Ω i (v t) (Dv i t)

/-- **`L²(0, T; H¹(Ω))` with a lateral trace.** `IsL2H1 T Ω v Dv`, `vΓ ∈ L²(Σ)`, and for almost
every `t ∈ (0, T)`, `vΓ t` is a trace of `v t` on `∂Ω`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society
(2010), §5.9.2 and §5.5, Theorem 1; H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a
phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580
(arXiv:2010.03767v1), Theorem 1, (2.3). -/
def IsL2H1Trace (T : ℝ) (Ω : Set (E d)) (v : ℝ → E d → ℝ) (Dv : Fin d → ℝ → E d → ℝ)
    (vΓ : ℝ → E d → ℝ) : Prop :=
  IsL2H1 T Ω v Dv ∧ MemLp (Function.uncurry vΓ) 2 (lateralMeasure T Ω) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), IsTrace Ω (v t) (fun i => Dv i t) (vΓ t)

/-- **The space `L²(0, T; H²_n(Ω))`.** `IsL2H1 T Ω v Dv`, each `IsL2H1 T Ω (Dv i) (D2v i)`, and for
almost every `t ∈ (0, T)` the weak Neumann condition `∂_n (v t) = 0` (`IsNeumannZero`).

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society
(2010), §5.9.2 (the spaces `Lᵖ(0, T; X)`); H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control
of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021),
1555–1580 (arXiv:2010.03767v1), Theorem 1. -/
def IsL2H2N (T : ℝ) (Ω : Set (E d)) (v : ℝ → E d → ℝ) (Dv : Fin d → ℝ → E d → ℝ)
    (D2v : Fin d → Fin d → ℝ → E d → ℝ) : Prop :=
  IsL2H1 T Ω v Dv ∧ (∀ i, IsL2H1 T Ω (Dv i) (D2v i)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IsNeumannZero Ω (fun i => Dv i t) (fun i j => D2v i j t)

/-- **The space `L^∞(0, T; H¹(Ω))`.** There is a constant `C` with `‖v t‖_{L²(Ω)} ≤ C` and
`‖Dv i t‖_{L²(Ω)} ≤ C` for almost every `t ∈ (0, T)` and every `i`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society
(2010), §5.9.2 (the spaces `L^∞(0, T; X)`); H. Garcke, K. F. Lam, A. Signori, "Sparse optimal
control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021),
1555–1580 (arXiv:2010.03767v1), Theorem 1. -/
def IsLinfH1 (T : ℝ) (Ω : Set (E d)) (v : ℝ → E d → ℝ) (Dv : Fin d → ℝ → E d → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    eLpNorm (v t) 2 (volume.restrict Ω) ≤ ENNReal.ofReal C ∧
      ∀ i, eLpNorm (Dv i t) 2 (volume.restrict Ω) ≤ ENNReal.ofReal C

/-- **Continuity into `L²(Ω)` on `[0, T]`.** `v t ∈ L²(Ω)` for every `t ∈ [0, T]`, and
`‖v t - v s‖_{L²(Ω)} → 0` as `t → s` within `[0, T]`, for every `s ∈ [0, T]`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society
(2010), §5.9.2 (the spaces `C([0, T]; X)`); H. Garcke, K. F. Lam, A. Signori, "Sparse optimal
control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021),
1555–1580 (arXiv:2010.03767v1), Theorem 1. -/
def IsContL2 (T : ℝ) (Ω : Set (E d)) (v : ℝ → E d → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemLp (v t) 2 (volume.restrict Ω)) ∧
    ∀ s ∈ Icc 0 T,
      Tendsto (fun t => eLpNorm (v t - v s) 2 (volume.restrict Ω)) (𝓝[Icc 0 T] s) (𝓝 0)

/-- **Displacements in `L^∞(0, T; X(Ω) ∩ W^{1,p}(Ω))`.** Each component `u i` is in
`L²(0, T; H¹(Ω))` with gradient witnesses `Du i j = ∂ⱼ uᵢ` and lateral trace `uΓ i`, the trace
vanishes almost everywhere on `(0, T) × Γ_D` for `lateralMeasure T Ω`, and for some exponent
`p > 2` there is a constant `C` with `‖u i t‖_{Lᵖ(Ω)} ≤ C` and `‖Du i j t‖_{Lᵖ(Ω)} ≤ C` for almost
every `t ∈ (0, T)`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Theorem 1.
-/
def IsDisplacement (T : ℝ) (Ω ΓD : Set (E d)) (u : Fin d → ℝ → E d → ℝ)
    (Du : Fin d → Fin d → ℝ → E d → ℝ) (uΓ : Fin d → ℝ → E d → ℝ) : Prop :=
  (∀ i, IsL2H1Trace T Ω (u i) (Du i) (uΓ i) ∧
    ∀ᵐ z ∂(lateralMeasure T Ω).restrict (univ ×ˢ ΓD), uΓ i z.1 z.2 = 0) ∧
  ∃ p : ℝ≥0∞, 2 < p ∧ ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ i,
    eLpNorm (u i t) p (volume.restrict Ω) ≤ ENNReal.ofReal C ∧
      ∀ j, eLpNorm (Du i j t) p (volume.restrict Ω) ≤ ENNReal.ofReal C

/-! ### Domains -/

/-- **`C^{1,1}` boundary.** Near every boundary point `x ∈ ∂Ω` the set `Ω` lies below the graph of
a `C^{1,1}` function: there are `r > 0`, a unit vector `ν` and a `C¹` function `a : ℝᵈ → ℝ` with
Lipschitz derivative, constant along `ν` (`a (y + s ν) = a y`), such that
`Ω ∩ B(x, r) = {y ∈ B(x, r) | ⟪y, ν⟫ < a y}`.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society
(2010), Appendix C.1 (`C^k` boundaries); H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control
of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021),
1555–1580 (arXiv:2010.03767v1), Section 1. -/
def HasC11Boundary (Ω : Set (E d)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ r > 0, ∃ ν : E d, ‖ν‖ = 1 ∧ ∃ a : E d → ℝ, ContDiff ℝ 1 a ∧
    (∃ K, LipschitzWith K (fderiv ℝ a)) ∧ (∀ y (s : ℝ), a (y + s • ν) = a y) ∧
    Ω ∩ Metric.ball x r = {y ∈ Metric.ball x r | inner ℝ y ν < a y}

/-! ### The control problem -/

/-- **Data of the elastic phase-field control problem.** The domain `Ω ⊆ ℝᵈ` with boundary parts
`ΓD` (clamped) and `ΓN` (traction), the horizon `T`; the constants `β`, `B`, `κ`, `χ`,
`λ_a = lamA`, `λ_p = lamP`, `λ_c = lamC`, `σ_c = sigC`; the elasticity tensor `𝒞 = C`, the
eigenstrain tensors `ℰ̄ = Ebar` and `ℰ* = Estar`, the traction `g = traction` on `ΓN`; the
potential `Ψ`, the functions `f, h, k : ℝ → ℝ` and `g : ℝ^{d×d} → ℝ` (`gStress`), the weight
`n(x, r)` of the stress cost; the initial data `φ₀`, `σ₀`; the targets `φ_Q`, `φ_Ω`; the cost
weights `α_Ω, α_Q, α_ℰ, γ₁, …, γ₅`; the box `w₁lo ≤ w₁ ≤ w₁hi` for the boundary supply and the bound
`wbar` of the drug schedules.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (1.1),
(1.4), (2.2) and (5.1). -/
structure ControlProblem (d : ℕ) where
  /-- The domain `Ω`. -/
  Ω : Set (E d)
  /-- The clamped boundary part `Γ_D`. -/
  ΓD : Set (E d)
  /-- The traction boundary part `Γ_N`. -/
  ΓN : Set (E d)
  /-- The horizon `T`. -/
  T : ℝ
  /-- The nutrient relaxation constant `β`. -/
  β : ℝ
  /-- The capillary supply rate `B`. -/
  B : ℝ
  /-- The boundary exchange coefficient `κ`. -/
  κ : ℝ
  /-- The chemotactic sensitivity `χ`. -/
  χ : ℝ
  /-- The apoptosis rate `λ_a`. -/
  lamA : ℝ
  /-- The proliferation rate `λ_p`. -/
  lamP : ℝ
  /-- The consumption rate `λ_c`. -/
  lamC : ℝ
  /-- The capillary nutrient concentration `σ_c`. -/
  sigC : ℝ
  /-- The elasticity tensor `𝒞`. -/
  C : Tensor4 d
  /-- The constant eigenstrain `ℰ̄`. -/
  Ebar : Tensor2 d
  /-- The Vegard tensor `ℰ*`. -/
  Estar : Tensor2 d
  /-- The traction `g` on `Γ_N`, by components. -/
  traction : Fin d → E d → ℝ
  /-- The potential `Ψ`. -/
  Ψ : ℝ → ℝ
  /-- The proliferation function `f`. -/
  f : ℝ → ℝ
  /-- The stress response `g` of proliferation. -/
  gStress : Tensor2 d → ℝ
  /-- The consumption function `h`. -/
  h : ℝ → ℝ
  /-- The apoptosis function `k`. -/
  k : ℝ → ℝ
  /-- The weight `n(x, r)` of the stress cost. -/
  n : E d → ℝ → ℝ
  /-- The initial phase field `φ₀`. -/
  φ₀ : E d → ℝ
  /-- The initial nutrient `σ₀`. -/
  σ₀ : E d → ℝ
  /-- The space-time target `φ_Q`. -/
  φQ : ℝ → E d → ℝ
  /-- The final-time target `φ_Ω`. -/
  φΩ : E d → ℝ
  /-- The weight `α_Ω`. -/
  αΩ : ℝ
  /-- The weight `α_Q`. -/
  αQ : ℝ
  /-- The weight `α_ℰ`. -/
  αE : ℝ
  /-- The weight `γ₁`. -/
  γ₁ : ℝ
  /-- The weight `γ₂`. -/
  γ₂ : ℝ
  /-- The weight `γ₃`. -/
  γ₃ : ℝ
  /-- The weight `γ₄`. -/
  γ₄ : ℝ
  /-- The weight `γ₅`. -/
  γ₅ : ℝ
  /-- The lower bound `w̲₁` of the boundary supply. -/
  w₁lo : ℝ → E d → ℝ
  /-- The upper bound `w̄₁` of the boundary supply. -/
  w₁hi : ℝ → E d → ℝ
  /-- The bound `w̄` of the drug schedules. -/
  wbar : ℝ

/-- **Controls.** A boundary nutrient supply `w₁ : (0, T) × ∂Ω → ℝ` (curried) and drug schedules
`w₂, w₃ : (0, T) → ℝ`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (2.2) and
(5.1). -/
structure Control (d : ℕ) where
  /-- The boundary nutrient supply `w₁`. -/
  w₁ : ℝ → E d → ℝ
  /-- The cytotoxic schedule `w₂`. -/
  w₂ : ℝ → ℝ
  /-- The nutrient-modulating schedule `w₃`. -/
  w₃ : ℝ → ℝ

/-- **State variables with their derivative witnesses.** The phase field `φ` with weak gradient
`Dφ` and weak Hessian `D2φ`, the chemical potential `μ` with gradient `Dμ`, the nutrient `σ` with
gradient `Dσ` and lateral trace `σΓ`, the displacement `u` with gradients `Du i j = ∂ⱼ uᵢ` and
lateral trace `uΓ`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (1.1) and
Theorem 1. -/
structure State (d : ℕ) where
  /-- The phase field `φ`. -/
  φ : ℝ → E d → ℝ
  /-- The weak gradient of `φ`. -/
  Dφ : Fin d → ℝ → E d → ℝ
  /-- The weak Hessian of `φ`. -/
  D2φ : Fin d → Fin d → ℝ → E d → ℝ
  /-- The chemical potential `μ`. -/
  μ : ℝ → E d → ℝ
  /-- The weak gradient of `μ`. -/
  Dμ : Fin d → ℝ → E d → ℝ
  /-- The nutrient `σ`. -/
  σ : ℝ → E d → ℝ
  /-- The weak gradient of `σ`. -/
  Dσ : Fin d → ℝ → E d → ℝ
  /-- The lateral trace of `σ`. -/
  σΓ : ℝ → E d → ℝ
  /-- The displacement `u`, by components. -/
  u : Fin d → ℝ → E d → ℝ
  /-- The weak gradient `Du i j = ∂ⱼ uᵢ`. -/
  Du : Fin d → Fin d → ℝ → E d → ℝ
  /-- The lateral trace of `u`. -/
  uΓ : Fin d → ℝ → E d → ℝ

/-- **Adjoint variables with their derivative witnesses.** `p` with weak gradient `Dp` and weak
Hessian `D2p`, `q`, `r` with gradient `Dr` and lateral trace `rΓ`, and the vector field `s` with
gradients `Ds i j = ∂ⱼ sᵢ` and lateral trace `sΓ`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.15) and
Theorem 6. -/
structure Adjoint (d : ℕ) where
  /-- The adjoint phase variable `p`. -/
  p : ℝ → E d → ℝ
  /-- The weak gradient of `p`. -/
  Dp : Fin d → ℝ → E d → ℝ
  /-- The weak Hessian of `p`. -/
  D2p : Fin d → Fin d → ℝ → E d → ℝ
  /-- The adjoint chemical potential `q`. -/
  q : ℝ → E d → ℝ
  /-- The adjoint nutrient `r`. -/
  r : ℝ → E d → ℝ
  /-- The weak gradient of `r`. -/
  Dr : Fin d → ℝ → E d → ℝ
  /-- The lateral trace of `r`. -/
  rΓ : ℝ → E d → ℝ
  /-- The adjoint displacement `s`, by components. -/
  s : Fin d → ℝ → E d → ℝ
  /-- The weak gradient `Ds i j = ∂ⱼ sᵢ`. -/
  Ds : Fin d → Fin d → ℝ → E d → ℝ
  /-- The lateral trace of `s`. -/
  sΓ : Fin d → ℝ → E d → ℝ

/-- **Sign subgradient of a non-negative control.** `λ ∈ L^∞(0, T)` and, for almost every
`t ∈ (0, T)`, `λ t ∈ [-1, 1]` with `λ t = 1` where `w t > 0` ((4.1) for a control with values in
`[0, wbar]`).

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.1), and
(5.5) for non-negative controls. -/
def IsSignSubgradient (T : ℝ) (w lam : ℝ → ℝ) : Prop :=
  MemLp lam ⊤ (volume.restrict (Ioo 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), lam t ∈ Icc (-1) 1 ∧ (0 < w t → lam t = 1)

namespace ControlProblem

variable (P : ControlProblem d)

/-- **Linearized strain.** `ℰ(u)ᵢⱼ = (∂ⱼ uᵢ + ∂ᵢ uⱼ) / 2` at `(t, x)`, from gradient witnesses
`Du i j = ∂ⱼ uᵢ`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 1,
after (1.1). -/
noncomputable def strain (Du : Fin d → Fin d → ℝ → E d → ℝ) (t : ℝ) (x : E d) : Tensor2 d :=
  fun i j => (Du i j t x + Du j i t x) / 2

/-- **Stress.** `𝒲_{,ℰ}(φ, ℰ) = 𝒞(ℰ - ℰ̄ - φ ℰ*)` for a phase value `φ` and a strain `ℰ`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 1,
after (1.1). -/
def stress (φ : ℝ) (Eu : Tensor2 d) : Tensor2 d :=
  apply4 P.C (fun i j => Eu i j - P.Ebar i j - φ * P.Estar i j)

/-- **Growth term.** `U = λ_p σ f(φ) g(𝒲) - (λ_a + w₂) k(φ)` for a cytotoxic dose `w₂`, phase `φ`,
nutrient `σ` and stress `𝒲`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 1,
the growth term `U` between (1.1) and (1.2), with `w₂ = m(t)`. -/
def growth (w₂ φ σ : ℝ) (W : Tensor2 d) : ℝ :=
  P.lamP * σ * P.f φ * P.gStress W - (P.lamA + w₂) * P.k φ

/-- **Nutrient source.** `S = -h(φ)(λ_c σ - w₃) + B(σ_c - σ)` for a dose `w₃`, phase `φ` and
nutrient `σ`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 1,
the source term `S` after (1.3), with `w₃ = s(t)`. -/
def nutrientSource (w₃ φ σ : ℝ) : ℝ :=
  -P.h φ * (P.lamC * σ - w₃) + P.B * (P.sigC - σ)

/-- **Stress of a state at `(t, x)`.** `𝒲 = 𝒞(ℰ(u) - ℰ̄ - φ ℰ*)` evaluated at `(t, x)`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 1,
after (1.1). -/
noncomputable def stressAt (X : State d) (t : ℝ) (x : E d) : Tensor2 d :=
  P.stress (X.φ t x) (strain X.Du t x)

/-- **Weak solution of the state system** for the control `w`, following (1.1) and its weak form
(2.3) with the time derivative moved onto the test function.
Regularity: `φ ∈ L^∞(0, T; H¹) ∩ L²(0, T; H²_n)`, continuous into `L²(Ω)`
with `φ(0) = φ₀`; `μ ∈ L²(0, T; H¹)`; `σ ∈ L²(0, T; H¹) ∩ L^∞(Q)` with lateral trace `σΓ`, and, if
`β > 0`, continuous into `L²(Ω)` with `σ(0) = σ₀`; `u ∈ L^∞(0, T; X(Ω) ∩ W^{1,p})` for some
`p > 2`. Equations, for every `θ ∈ C_c^∞((0, T))`, every `ζ ∈ H¹(Ω)` (weak gradient `Dζ`, trace
`ζΓ`) and every `η ∈ X(Ω)`, with `𝒲 = 𝒞(ℰ(u) - ℰ̄ - φℰ*)`:

* `∫_Q -θ' φ ζ + θ (∇μ · ∇ζ - U ζ) = 0`;
* `∫_Q θ (μ ζ - ∇φ · ∇ζ - Ψ'(φ) ζ + χ σ ζ + (𝒲 : ℰ*) ζ) = 0`;
* `∫_Q -β θ' σ ζ + θ (∇σ · ∇ζ - S ζ) + ∫_Σ θ κ (σΓ - w₁) ζΓ = 0`;
* `∫_Q θ 𝒲 : ∇η - (∫_0^T θ) ∫_{Γ_N} g · ηΓ = 0`.

Here `Ψ' = deriv Ψ`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (1.1) and
Theorem 1, (2.3). -/
def IsWeakSolution (w : Control d) (X : State d) : Prop :=
  (IsL2H2N P.T P.Ω X.φ X.Dφ X.D2φ ∧ IsLinfH1 P.T P.Ω X.φ X.Dφ ∧ IsContL2 P.T P.Ω X.φ ∧
    X.φ 0 =ᵐ[volume.restrict P.Ω] P.φ₀) ∧
  IsL2H1 P.T P.Ω X.μ X.Dμ ∧
  (IsL2H1Trace P.T P.Ω X.σ X.Dσ X.σΓ ∧
    (∃ M : ℝ, ∀ᵐ z ∂cylMeasure P.T P.Ω, |X.σ z.1 z.2| ≤ M) ∧
    (0 < P.β → IsContL2 P.T P.Ω X.σ ∧ X.σ 0 =ᵐ[volume.restrict P.Ω] P.σ₀)) ∧
  IsDisplacement P.T P.Ω P.ΓD X.u X.Du X.uΓ ∧
  (∀ θ, IsTimeTest P.T θ → ∀ ζ Dζ, IsH1 P.Ω ζ Dζ →
    ∫ z, (-(deriv θ z.1 * X.φ z.1 z.2 * ζ z.2) + θ z.1 * ((∑ i, X.Dμ i z.1 z.2 * Dζ i z.2) -
      P.growth (w.w₂ z.1) (X.φ z.1 z.2) (X.σ z.1 z.2) (P.stressAt X z.1 z.2) * ζ z.2))
      ∂cylMeasure P.T P.Ω = 0) ∧
  (∀ θ, IsTimeTest P.T θ → ∀ ζ Dζ, IsH1 P.Ω ζ Dζ →
    ∫ z, θ z.1 * (X.μ z.1 z.2 * ζ z.2 - (∑ i, X.Dφ i z.1 z.2 * Dζ i z.2) -
      deriv P.Ψ (X.φ z.1 z.2) * ζ z.2 + P.χ * X.σ z.1 z.2 * ζ z.2 +
      contract (P.stressAt X z.1 z.2) P.Estar * ζ z.2) ∂cylMeasure P.T P.Ω = 0) ∧
  (∀ θ, IsTimeTest P.T θ → ∀ ζ Dζ ζΓ, IsH1 P.Ω ζ Dζ → IsTrace P.Ω ζ Dζ ζΓ →
    (∫ z, (-(P.β * deriv θ z.1 * X.σ z.1 z.2 * ζ z.2) + θ z.1 *
      ((∑ i, X.Dσ i z.1 z.2 * Dζ i z.2) -
        P.nutrientSource (w.w₃ z.1) (X.φ z.1 z.2) (X.σ z.1 z.2) * ζ z.2))
      ∂cylMeasure P.T P.Ω) +
    ∫ z, θ z.1 * P.κ * (X.σΓ z.1 z.2 - w.w₁ z.1 z.2) * ζΓ z.2 ∂lateralMeasure P.T P.Ω = 0) ∧
  (∀ θ, IsTimeTest P.T θ → ∀ η Dη ηΓ, IsX P.Ω P.ΓD η Dη ηΓ →
    (∫ z, θ z.1 * contract (P.stressAt X z.1 z.2) (fun i j => Dη i j z.2)
      ∂cylMeasure P.T P.Ω) -
    (∫ t in Ioo 0 P.T, θ t) *
      ∫ x in P.ΓN, ∑ i, P.traction i x * ηΓ i x ∂surfaceMeasure P.Ω = 0)

/-- **Admissible controls** ((2.2) for `w₁` and (5.1) for `w₂`, `w₃`). `w₁` is
`lateralMeasure`-a.e. strongly measurable with `w₁lo ≤ w₁ ≤ w₁hi` almost everywhere on `Σ`, and
`w₂`, `w₃` are a.e. strongly measurable on `(0, T)` with `0 ≤ wᵢ ≤ wbar` almost everywhere.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (2.2) and
(5.1). -/
def Admissible (w : Control d) : Prop :=
  AEStronglyMeasurable (Function.uncurry w.w₁) (lateralMeasure P.T P.Ω) ∧
  (∀ᵐ z ∂lateralMeasure P.T P.Ω, P.w₁lo z.1 z.2 ≤ w.w₁ z.1 z.2 ∧ w.w₁ z.1 z.2 ≤ P.w₁hi z.1 z.2) ∧
  AEStronglyMeasurable w.w₂ (volume.restrict (Ioo 0 P.T)) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 P.T), 0 ≤ w.w₂ t ∧ w.w₂ t ≤ P.wbar) ∧
  AEStronglyMeasurable w.w₃ (volume.restrict (Ioo 0 P.T)) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 P.T), 0 ≤ w.w₃ t ∧ w.w₃ t ≤ P.wbar)

/-- **Cost functional** (1.4).
`J = α_Ω/2 ∫_Ω (φ(T) - φ_Ω)² + α_Q/2 ∫_Q (φ - φ_Q)² + α_ℰ/2 ∫_Q n(x, φ) |𝒲|² +`
`γ₁/2 ∫_Σ w₁² + γ₂/2 ∫_0^T w₂² + γ₃/2 ∫_0^T w₃² + γ₄ ∫_0^T |w₂| + γ₅ ∫_0^T |w₃|`,
with `φ(T) = X.φ P.T` the value of the state's phase field at the horizon.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (1.4). -/
noncomputable def cost (X : State d) (w : Control d) : ℝ :=
  P.αΩ / 2 * (∫ x in P.Ω, (X.φ P.T x - P.φΩ x) ^ 2) +
  P.αQ / 2 * (∫ z, (X.φ z.1 z.2 - P.φQ z.1 z.2) ^ 2 ∂cylMeasure P.T P.Ω) +
  P.αE / 2 * (∫ z, P.n z.2 (X.φ z.1 z.2) * frobSq (P.stressAt X z.1 z.2) ∂cylMeasure P.T P.Ω) +
  P.γ₁ / 2 * (∫ z, w.w₁ z.1 z.2 ^ 2 ∂lateralMeasure P.T P.Ω) +
  P.γ₂ / 2 * (∫ t in Ioo 0 P.T, w.w₂ t ^ 2) + P.γ₃ / 2 * (∫ t in Ioo 0 P.T, w.w₃ t ^ 2) +
  P.γ₄ * (∫ t in Ioo 0 P.T, |w.w₂ t|) + P.γ₅ * (∫ t in Ioo 0 P.T, |w.w₃ t|)

/-- **Optimal control.** `w` is admissible with weak solution `X`, and `cost X w ≤ cost X' w'` for
every admissible `w'` and every weak solution `X'` for `w'`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Theorem 2.
-/
def IsOptimal (w : Control d) (X : State d) : Prop :=
  P.Admissible w ∧ P.IsWeakSolution w X ∧
    ∀ w' X', P.Admissible w' → P.IsWeakSolution w' X' → P.cost X w ≤ P.cost X' w'

/-- **Right-hand side `f₁` of the adjoint phase equation** at a point `x` with phase `φ`, target
value `φq` and stress `𝒲`:
`f₁ = α_Q (φ - φq) + (α_ℰ/2) ∂ᵣn(x, φ) |𝒲|² - α_ℰ n(x, φ) 𝒲 : 𝒞ℰ*`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.15). -/
noncomputable def adjF1 (x : E d) (φ φq : ℝ) (W : Tensor2 d) : ℝ :=
  P.αQ * (φ - φq) + P.αE / 2 * deriv (P.n x) φ * frobSq W -
    P.αE * P.n x φ * contract W (apply4 P.C P.Estar)

/-- **Coupling term `𝒢` of the adjoint phase equation** for doses `w₂`, `w₃`, state values `φ`,
`σ`, stress `𝒲`, adjoint values `p`, `q`, `r` and adjoint strain `ℰ(s)`:
`𝒢 = Ψ''(φ) q + (λ_a + w₂) k'(φ) p + q 𝒞ℰ* : ℰ* -`
`λ_p σ p (f'(φ) g(𝒲) - f(φ) g'(𝒲) : 𝒞ℰ*) + h'(φ)(λ_c σ - w₃) r + 𝒞ℰ* : ℰ(s)`, with
`Ψ'' = iteratedDeriv 2 Ψ` and `g'` the tensor derivative (`tensorDeriv`).

The source prints a plus sign before `f(φ) g'(𝒲) : 𝒞ℰ*`. The minus sign is the one of its
linearised system (4.3b): the stress `𝒲` contains `-φ 𝒞ℰ*`, so its derivative in `φ` is `-𝒞ℰ*`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.15). -/
noncomputable def adjG (w₂ w₃ φ σ : ℝ) (W : Tensor2 d) (p q r : ℝ) (Es : Tensor2 d) : ℝ :=
  iteratedDeriv 2 P.Ψ φ * q + (P.lamA + w₂) * deriv P.k φ * p +
    q * contract (apply4 P.C P.Estar) P.Estar -
    P.lamP * σ * p * (deriv P.f φ * P.gStress W -
      P.f φ * contract (tensorDeriv P.gStress W) (apply4 P.C P.Estar)) +
    deriv P.h φ * (P.lamC * σ - w₃) * r + contract (apply4 P.C P.Estar) Es

/-- **Coupling term `𝒦` of the adjoint nutrient equation.**
`𝒦 = h(φ) λ_c r - λ_p f(φ) g(𝒲) p - χ q`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.15). -/
def adjK (φ : ℝ) (W : Tensor2 d) (p q r : ℝ) : ℝ :=
  P.h φ * P.lamC * r - P.lamP * P.f φ * P.gStress W * p - P.χ * q

/-- **Coupling tensor `ℋ` of the adjoint displacement equation.**
`ℋ = q ℰ* + λ_p p σ f(φ) g'(𝒲)`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.15). -/
noncomputable def adjH (φ σ : ℝ) (W : Tensor2 d) (p q : ℝ) : Tensor2 d :=
  fun i j => q * P.Estar i j + P.lamP * p * σ * P.f φ * tensorDeriv P.gStress W i j

/-- **Weak solution of the adjoint system** for the control `w` with state `X`, following (4.15)
and its weak form (4.16), except for two signs, one in the last equation and one in the coupling
term `𝒢` (`adjG`), with the time derivative moved onto the test function.
Regularity: `p ∈ L²(0, T; H²_n)`, continuous into
`L²(Ω)` with `p(T) = α_Ω (φ(T) - φ_Ω)`; `q ∈ L²(Q)`; `r ∈ L²(0, T; H¹)` with lateral trace `rΓ`,
and, if `β > 0`, continuous into `L²(Ω)` with `r(T) = 0`; `s ∈ L²(0, T; X(Ω))`. Equations, for
every `θ ∈ C_c^∞((0, T))`, every `ζ ∈ H²_n(Ω)` (resp. `ζ ∈ H¹(Ω)` with trace `ζΓ`) and every
`η ∈ X(Ω)`, with `𝒲 = 𝒞(ℰ(u) - ℰ̄ - φℰ*)`:

* `∫_Q θ' p ζ - θ q Δζ + θ (𝒢 - f₁) ζ = 0`;
* `∫_Q θ (-q ζ + ∇p · ∇ζ) = 0`;
* `∫_Q β θ' r ζ + θ (∇r · ∇ζ + B r ζ + 𝒦 ζ) + ∫_Σ θ κ rΓ ζΓ = 0`;
* `∫_Q θ (𝒞(ℰ(s) + ℋ) : ∇η + α_ℰ n(x, φ) 𝒞𝒲 : ∇η) = 0`.

The last equation is the weak form of `f₂ = div(𝒞(ℰ(s) + ℋ))` in (4.15), with
`f₂ = -div(α_ℰ n(·, φ) 𝒞𝒲)`. The source prints `(𝒞(ℰ(s) + ℋ), ∇η) - (f₂, η)` in (4.16), which has
the opposite sign in the second term. The plus sign is the one that the derivative of the cost
needs: the variation `v` of the displacement enters it through `α_ℰ n(x, φ) 𝒲 : 𝒞ℰ(v)`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.15) and
Theorem 6, (4.16). -/
def IsAdjoint (w : Control d) (X : State d) (Y : Adjoint d) : Prop :=
  (IsL2H2N P.T P.Ω Y.p Y.Dp Y.D2p ∧ IsContL2 P.T P.Ω Y.p ∧
    Y.p P.T =ᵐ[volume.restrict P.Ω] fun x => P.αΩ * (X.φ P.T x - P.φΩ x)) ∧
  MemLp (Function.uncurry Y.q) 2 (cylMeasure P.T P.Ω) ∧
  (IsL2H1Trace P.T P.Ω Y.r Y.Dr Y.rΓ ∧
    (0 < P.β → IsContL2 P.T P.Ω Y.r ∧ Y.r P.T =ᵐ[volume.restrict P.Ω] 0)) ∧
  (∀ i, IsL2H1Trace P.T P.Ω (Y.s i) (Y.Ds i) (Y.sΓ i) ∧
    ∀ᵐ z ∂(lateralMeasure P.T P.Ω).restrict (univ ×ˢ P.ΓD), Y.sΓ i z.1 z.2 = 0) ∧
  (∀ θ, IsTimeTest P.T θ → ∀ ζ Dζ D2ζ, IsH2N P.Ω ζ Dζ D2ζ →
    ∫ z, (deriv θ z.1 * Y.p z.1 z.2 * ζ z.2 - θ z.1 * Y.q z.1 z.2 * (∑ i, D2ζ i i z.2) +
      θ z.1 * (P.adjG (w.w₂ z.1) (w.w₃ z.1) (X.φ z.1 z.2) (X.σ z.1 z.2) (P.stressAt X z.1 z.2)
          (Y.p z.1 z.2) (Y.q z.1 z.2) (Y.r z.1 z.2) (strain Y.Ds z.1 z.2) -
        P.adjF1 z.2 (X.φ z.1 z.2) (P.φQ z.1 z.2) (P.stressAt X z.1 z.2)) * ζ z.2)
      ∂cylMeasure P.T P.Ω = 0) ∧
  (∀ θ, IsTimeTest P.T θ → ∀ ζ Dζ, IsH1 P.Ω ζ Dζ →
    ∫ z, θ z.1 * (-(Y.q z.1 z.2 * ζ z.2) + ∑ i, Y.Dp i z.1 z.2 * Dζ i z.2)
      ∂cylMeasure P.T P.Ω = 0) ∧
  (∀ θ, IsTimeTest P.T θ → ∀ ζ Dζ ζΓ, IsH1 P.Ω ζ Dζ → IsTrace P.Ω ζ Dζ ζΓ →
    (∫ z, (P.β * deriv θ z.1 * Y.r z.1 z.2 * ζ z.2 + θ z.1 *
      ((∑ i, Y.Dr i z.1 z.2 * Dζ i z.2) + P.B * Y.r z.1 z.2 * ζ z.2 +
        P.adjK (X.φ z.1 z.2) (P.stressAt X z.1 z.2) (Y.p z.1 z.2) (Y.q z.1 z.2)
          (Y.r z.1 z.2) * ζ z.2)) ∂cylMeasure P.T P.Ω) +
    ∫ z, θ z.1 * P.κ * Y.rΓ z.1 z.2 * ζΓ z.2 ∂lateralMeasure P.T P.Ω = 0) ∧
  (∀ θ, IsTimeTest P.T θ → ∀ η Dη ηΓ, IsX P.Ω P.ΓD η Dη ηΓ →
    ∫ z, θ z.1 * (contract (apply4 P.C (fun i j => strain Y.Ds z.1 z.2 i j +
        P.adjH (X.φ z.1 z.2) (X.σ z.1 z.2) (P.stressAt X z.1 z.2) (Y.p z.1 z.2)
          (Y.q z.1 z.2) i j)) (fun i j => Dη i j z.2) +
      P.αE * P.n z.2 (X.φ z.1 z.2) *
        contract (apply4 P.C (P.stressAt X z.1 z.2)) (fun i j => Dη i j z.2))
      ∂cylMeasure P.T P.Ω = 0)

/-- **First-order optimality system** ((4.1)–(4.2)) for the control `w` with state `X` and adjoint
variables `Y`: there are sign subgradients `λ₂` of `w₂` and `λ₃` of `w₃`
(`IsSignSubgradient`) such that for every admissible `y`,
`0 ≤ ∫_Σ (κ rΓ + γ₁ w₁)(y₁ - w₁) + ∫_0^T (γ₂ w₂ + γ₄ λ₂ - ∫_Ω k(φ) p)(y₂ - w₂) +`
`∫_0^T (γ₃ w₃ + γ₅ λ₃ + ∫_Ω h(φ) r)(y₃ - w₃)`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Theorem 3,
(4.1)–(4.2). -/
def FirstOrderConditions (w : Control d) (X : State d) (Y : Adjoint d) : Prop :=
  ∃ lam₂ lam₃ : ℝ → ℝ, IsSignSubgradient P.T w.w₂ lam₂ ∧ IsSignSubgradient P.T w.w₃ lam₃ ∧
    ∀ y : Control d, P.Admissible y →
      0 ≤ (∫ z, (P.κ * Y.rΓ z.1 z.2 + P.γ₁ * w.w₁ z.1 z.2) * (y.w₁ z.1 z.2 - w.w₁ z.1 z.2)
          ∂lateralMeasure P.T P.Ω) +
        (∫ t in Ioo 0 P.T, (P.γ₂ * w.w₂ t + P.γ₄ * lam₂ t -
          ∫ x in P.Ω, P.k (X.φ t x) * Y.p t x) * (y.w₂ t - w.w₂ t)) +
        ∫ t in Ioo 0 P.T, (P.γ₃ * w.w₃ t + P.γ₅ * lam₃ t +
          ∫ x in P.Ω, P.h (X.φ t x) * Y.r t x) * (y.w₃ t - w.w₃ t)

/-! ### Hypotheses -/

/-- **`C² ∩ W^{2,∞}` on the line.** `F` is `C²` and `F`, `F'` and `F''` are bounded by a common
constant.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (A3) and
(A6). -/
def IsC2Bounded (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 F ∧ ∃ K : ℝ, ∀ r, |F r| ≤ K ∧ |deriv F r| ≤ K ∧ |iteratedDeriv 2 F r| ≤ K

/-- **Hypotheses on the domain.** `2 ≤ d ≤ 3`, `T > 0`; `Ω` is open, bounded and connected, and
convex or with `C^{1,1}` boundary; `Γ_D` and `Γ_N` are relatively open in `∂Ω`, disjoint,
`∂Ω = cl Γ_D ∪ cl Γ_N`, and both have positive `(d - 1)`-dimensional Hausdorff measure.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Section 1.
-/
def DomainHypotheses : Prop :=
  2 ≤ d ∧ d ≤ 3 ∧ 0 < P.T ∧ IsOpen P.Ω ∧ Bornology.IsBounded P.Ω ∧ IsConnected P.Ω ∧
    (Convex ℝ P.Ω ∨ HasC11Boundary P.Ω) ∧
    (∃ U : Set (E d), IsOpen U ∧ P.ΓD = U ∩ frontier P.Ω) ∧
    (∃ U : Set (E d), IsOpen U ∧ P.ΓN = U ∩ frontier P.Ω) ∧
    Disjoint P.ΓD P.ΓN ∧ frontier P.Ω = closure P.ΓD ∪ closure P.ΓN ∧
    0 < Measure.hausdorffMeasure ((d : ℝ) - 1) P.ΓD ∧
    0 < Measure.hausdorffMeasure ((d : ℝ) - 1) P.ΓN

/-- **Hypotheses (A1)–(A8) and the control bounds.**

* (A1) `g ∈ L²(Γ_N)^d`; `β, B, κ, χ, λ_a, λ_p, λ_c, σ_c ≥ 0`, with `B ≠ 0` or `κ ≠ 0` if `β = 0`;
  `ℰ̄`, `ℰ*` symmetric; `𝒞` with the symmetries `𝒞ᵢⱼₖₗ = 𝒞ₖₗᵢⱼ = 𝒞ⱼᵢₖₗ` and
  `ℰ : 𝒞ℰ ≥ c₀ |ℰ|²` for symmetric `ℰ`, some `c₀ > 0`.
* (A2) `Ψ = Ψ₁ + Ψ₂ ≥ 0` with `Ψᵢ ∈ C³`, `Ψ₁` convex and non-negative, and a constant `K` with
  `|Ψ₂''(r)| ≤ K`, `|Ψ₁'''(r)| ≤ K(1 + |r|)`, `|Ψ'(r) - Ψ'(z)| ≤ K(1 + r² + z²)|r - z|`,
  `|Ψ''(r) - Ψ''(z)| ≤ K(1 + |r| + |z|)|r - z|`.
* (A3), (A6) `f, h, k ∈ C² ∩ W^{2,∞}(ℝ)` (`IsC2Bounded`), `h ≥ 0`, `g ∈ C²` with `g`, `Dg`, `D²g`
  bounded; `n` is measurable in `x` for each `r`, and for almost every `x ∈ Ω`, `n(x, ·)` is `C¹`
  and non-negative, with `n(x, ·)` and `∂ᵣn(x, ·)` bounded by a constant independent of `x`.
* (A5) `φ₀ ∈ H¹(Ω)`, `σ₀` measurable, and a constant `M ≥ σ_c` with `0 ≤ σ₀ ≤ M` a.e. in `Ω` and
  `|w₁lo|, |w₁hi| ≤ M` a.e. on `Σ` (the constant `M` bounding `σ₀` and the box in (2.2)).
* (2.2) `w₁lo`, `w₁hi` are a.e. strongly measurable on `Σ` with `w₁lo ≤ w₁hi` a.e.; (5.1)
  `wbar > 0`. (A4), the bound on the drug schedules, is part of `Admissible`.
* (A7) `α_Ω, α_Q, α_ℰ, γ₁, …, γ₅ ≥ 0`, not all zero, `γ₂ > 0` if `γ₄ > 0` and `γ₃ > 0` if `γ₅ > 0`.
* (A8) `φ_Q ∈ L²(Q)` and `φ_Ω ∈ L²(Ω)`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (A1)–(A8)
of Section 2, (2.2) and (5.1). -/
def Assumptions : Prop :=
  P.DomainHypotheses ∧
  -- (A1)
  (∀ i, MemLp (P.traction i) 2 ((surfaceMeasure P.Ω).restrict P.ΓN)) ∧
  (0 ≤ P.β ∧ 0 ≤ P.B ∧ 0 ≤ P.κ ∧ 0 ≤ P.χ ∧ 0 ≤ P.lamA ∧ 0 ≤ P.lamP ∧ 0 ≤ P.lamC ∧
    0 ≤ P.sigC) ∧
  (P.β = 0 → P.B ≠ 0 ∨ P.κ ≠ 0) ∧ IsSymm2 P.Ebar ∧ IsSymm2 P.Estar ∧
  (∀ i j k l, P.C i j k l = P.C k l i j ∧ P.C i j k l = P.C j i k l) ∧
  (∃ c₀ > 0, ∀ A : Tensor2 d, IsSymm2 A → c₀ * frobSq A ≤ contract A (apply4 P.C A)) ∧
  -- (A2)
  (∃ Ψ₁ Ψ₂ : ℝ → ℝ, P.Ψ = Ψ₁ + Ψ₂ ∧ (∀ r, 0 ≤ P.Ψ r) ∧ ContDiff ℝ 3 Ψ₁ ∧ ContDiff ℝ 3 Ψ₂ ∧
    ConvexOn ℝ univ Ψ₁ ∧ (∀ r, 0 ≤ Ψ₁ r) ∧ ∃ K : ℝ, ∀ r z,
      |iteratedDeriv 2 Ψ₂ r| ≤ K ∧ |iteratedDeriv 3 Ψ₁ r| ≤ K * (1 + |r|) ∧
      |deriv P.Ψ r - deriv P.Ψ z| ≤ K * (1 + r ^ 2 + z ^ 2) * |r - z| ∧
      |iteratedDeriv 2 P.Ψ r - iteratedDeriv 2 P.Ψ z| ≤ K * (1 + |r| + |z|) * |r - z|) ∧
  -- (A3), (A6)
  IsC2Bounded P.f ∧ IsC2Bounded P.h ∧ IsC2Bounded P.k ∧ (∀ r, 0 ≤ P.h r) ∧
  (ContDiff ℝ 2 P.gStress ∧ ∃ K : ℝ, ∀ A, |P.gStress A| ≤ K ∧ ‖fderiv ℝ P.gStress A‖ ≤ K ∧
    ‖iteratedFDeriv ℝ 2 P.gStress A‖ ≤ K) ∧
  (∀ r, Measurable fun x => P.n x r) ∧
  (∃ K : ℝ, ∀ᵐ x ∂volume.restrict P.Ω, ContDiff ℝ 1 (P.n x) ∧
    ∀ r, 0 ≤ P.n x r ∧ P.n x r ≤ K ∧ |deriv (P.n x) r| ≤ K) ∧
  -- (A5)
  (∃ Dφ₀, IsH1 P.Ω P.φ₀ Dφ₀) ∧ AEStronglyMeasurable P.σ₀ (volume.restrict P.Ω) ∧
  (∃ M : ℝ, P.sigC ≤ M ∧ (∀ᵐ x ∂volume.restrict P.Ω, 0 ≤ P.σ₀ x ∧ P.σ₀ x ≤ M) ∧
    ∀ᵐ z ∂lateralMeasure P.T P.Ω, |P.w₁lo z.1 z.2| ≤ M ∧ |P.w₁hi z.1 z.2| ≤ M) ∧
  -- (2.2), (5.1)
  AEStronglyMeasurable (Function.uncurry P.w₁lo) (lateralMeasure P.T P.Ω) ∧
  AEStronglyMeasurable (Function.uncurry P.w₁hi) (lateralMeasure P.T P.Ω) ∧
  (∀ᵐ z ∂lateralMeasure P.T P.Ω, P.w₁lo z.1 z.2 ≤ P.w₁hi z.1 z.2) ∧ 0 < P.wbar ∧
  -- (A7)
  (0 ≤ P.αΩ ∧ 0 ≤ P.αQ ∧ 0 ≤ P.αE ∧ 0 ≤ P.γ₁ ∧ 0 ≤ P.γ₂ ∧ 0 ≤ P.γ₃ ∧ 0 ≤ P.γ₄ ∧
    0 ≤ P.γ₅) ∧
  (P.αΩ ≠ 0 ∨ P.αQ ≠ 0 ∨ P.αE ≠ 0 ∨ P.γ₁ ≠ 0 ∨ P.γ₂ ≠ 0 ∨ P.γ₃ ≠ 0 ∨ P.γ₄ ≠ 0 ∨
    P.γ₅ ≠ 0) ∧
  (0 < P.γ₄ → 0 < P.γ₂) ∧ (0 < P.γ₅ → 0 < P.γ₃) ∧
  -- (A8)
  MemLp (Function.uncurry P.φQ) 2 (cylMeasure P.T P.Ω) ∧ MemLp P.φΩ 2 (volume.restrict P.Ω)

end ControlProblem

/-! ### The pointwise sparsity step -/

/-- **Pointwise sparsity from the variational inequality** (Garcke–Lam–Signori, proof of
Theorem 7, from (4.2) with the sets (5.1)). Let `γ₂ > 0`, `γ₄ ≥ 0` and `wbar > 0`, let
`w ∈ [0, wbar]`, and let `λ ∈ [-1, 1]` with `λ = 1` if `w > 0`. If
`0 ≤ (γ₂ w + γ₄ λ - s)(y - w)` for every `y ∈ [0, wbar]`, then `w = 0` exactly when `s ≤ γ₄`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Theorem 7
and its proof, Section 5. -/
theorem eq_zero_iff_of_vi {γ₂ γ₄ wbar w s lam : ℝ} (hγ₂ : 0 < γ₂) (hγ₄ : 0 ≤ γ₄)
    (hwbar : 0 < wbar) (hw : w ∈ Icc 0 wbar) (hlam : lam ∈ Icc (-1) 1)
    (hpos : 0 < w → lam = 1)
    (hvi : ∀ y ∈ Icc 0 wbar, 0 ≤ (γ₂ * w + γ₄ * lam - s) * (y - w)) :
    w = 0 ↔ s ≤ γ₄ := by
  constructor
  · rintro rfl
    have h := hvi wbar ⟨hwbar.le, le_rfl⟩
    have h' : 0 ≤ γ₄ * lam - s := by
      have : 0 ≤ (γ₄ * lam - s) * wbar := by simpa using h
      exact nonneg_of_mul_nonneg_left this hwbar
    nlinarith [hlam.2]
  · intro hs
    by_contra hne
    have hw0 : 0 < w := lt_of_le_of_ne hw.1 (Ne.symm hne)
    have hl := hpos hw0
    subst hl
    have h := hvi 0 ⟨le_rfl, hwbar.le⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hs) hw0.le, mul_pos (mul_pos hγ₂ hw0) hw0, h]

/-- **Pointwise sparsity from the variational inequality, nutrient-drug form** (Garcke–Lam–
Signori, Theorem 7, second item). Let `γ₃ > 0`, `γ₅ ≥ 0` and `wbar > 0`, let `w ∈ [0, wbar]`, and
let `λ ∈ [-1, 1]` with `λ = 1` if `w > 0`. If `0 ≤ (γ₃ w + γ₅ λ + s)(y - w)` for every
`y ∈ [0, wbar]`, then `w = 0` exactly when `s ≥ -γ₅`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Theorem 7
and its proof, Section 5. -/
theorem eq_zero_iff_of_vi' {γ₃ γ₅ wbar w s lam : ℝ} (hγ₃ : 0 < γ₃) (hγ₅ : 0 ≤ γ₅)
    (hwbar : 0 < wbar) (hw : w ∈ Icc 0 wbar) (hlam : lam ∈ Icc (-1) 1)
    (hpos : 0 < w → lam = 1)
    (hvi : ∀ y ∈ Icc 0 wbar, 0 ≤ (γ₃ * w + γ₅ * lam + s) * (y - w)) :
    w = 0 ↔ -γ₅ ≤ s := by
  have key := eq_zero_iff_of_vi (s := -s) hγ₃ hγ₅ hwbar hw hlam hpos
    (fun y hy => by simpa [sub_neg_eq_add] using hvi y hy)
  rw [key]
  constructor <;> intro h <;> linarith

end Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
