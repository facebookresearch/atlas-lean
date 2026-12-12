/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Optimization.DirectionalSparsity
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Optimal therapies for a double-obstacle phase-field tumor model

The state of the tumor model of P. Colli, A. Signori and J. Sprekels is a quadruple
`(μ, φ, ξ, σ)` (chemical potential, tumor fraction, selection of `∂I_{[-1,1]}(φ)`, nutrient) on
the cylinder `Q = (0, T) × Ω`, `Ω ⊂ ℝ³`, solving with homogeneous Neumann conditions

* `α ∂ₜμ + ∂ₜφ - Δμ = P(φ)(σ + χ(1 - φ) - μ) - h(φ) u₁`,
* `β ∂ₜφ - Δφ + ξ + F₂'(φ) = μ + χ σ`, `ξ ∈ ∂I_{[-1,1]}(φ)`,
* `∂ₜσ - Δσ = -χ Δφ - P(φ)(σ + χ(1 - φ) - μ) + u₂`,

for a control `u = (u₁, u₂)` in the box `𝒰_ad`, with initial data `(μ₀, φ₀, σ₀)`. The cost is
`J = (b₁/2) ∬ |φ - φ̂_Q|² + (b₂/2) ∫ |φ(T) - φ̂_Ω|² + (b₀/2) ∬ |u|² + κ g(u)` with
`g(u) = ∑ᵢ ∫₀ᵀ ‖uᵢ(t, ·)‖_{L²(Ω)} dt`.

Points of the cylinder are pairs `(t, x)`, time first, and the cylinder carries the product of
Lebesgue measure on `(0, T)` and on `Ω`. The source's Bochner spaces are written with weak
derivatives on the cylinder whose witnesses lie in `L²(Q)`, a continuous-in-`L²(Ω)`
representative for the time traces, and space-time test functions that need not vanish on
`∂Ω` for the Neumann conditions.

## Main results

* `ae_sliceNorm_eq_zero_iff_of_variationalInequality`: if `Ω` is bounded, `b₀ > 0`, `κ ≥ 0` and
  `u̲ᵢ < 0 < ûᵢ` for `i = 1, 2`, then every admissible control `u` (an optimal one in particular)
  with a subgradient `l ∈ ∂g(u)` and functions `φ, p, r` on `Q` with `h(φ) p, r ∈ L²(Q)` that
  satisfy the variational inequality is directionally sparse in time:
  `‖u₁(t)‖ = 0 ↔ ‖h(φ(t)) p(t)‖ ≤ κ` and `‖u₂(t)‖ = 0 ↔ ‖r(t)‖ ≤ κ` for almost every `t`.

## References

* P. Colli, A. Signori, J. Sprekels, *Optimal control problems with sparsity for phase field
  tumor growth models involving variational inequalities*, arXiv:2104.09814 (2021): the state
  system (1.2)–(1.6), (1.11), Definition 2.1, hypotheses (A1)–(A4), (2.13)–(2.15), (C1)–(C4),
  Theorem 5.2 and Theorem 6.3; published as *Optimal Control Problems with Sparsity for Tumor
  Growth Models Involving Variational Inequalities*, J. Optim. Theory Appl. 194 (2022), 25–58.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.DoubleObstaclePhaseField

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.Optimization.DirectionalSparsity
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH1On IsWeakPartialDerivOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)

/-- **Physical space.** The model is posed in `ℝ³ = EuclideanSpace ℝ (Fin 3)`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Section 1. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- **Cylinder measure.** For `T : ℝ` and `Ω ⊆ ℝ³`, the measure on space-time points `(t, x)`
that is the product of Lebesgue measure restricted to `(0, T)` and Lebesgue measure restricted
to `Ω`, the measure of `Q = (0, T) × Ω`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Section 1 (the cylinder `Q`). -/
noncomputable abbrev cylinder (T : ℝ) (Ω : Set Space) : Measure (ℝ × Space) :=
  (volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)

/-- **Time derivative of a space-time function.** `timeDeriv ψ (t, x) = Dψ(t, x)(1, 0)`, the
Fréchet derivative of `ψ : ℝ × ℝ³ → ℝ` in the time direction; `0` where `ψ` is not
differentiable.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Section 2 (time derivatives in
weak form). -/
noncomputable def timeDeriv (ψ : ℝ × Space → ℝ) (z : ℝ × Space) : ℝ :=
  fderiv ℝ ψ z (1, 0)

/-- **Spatial partial derivative of a space-time function.** For `i : Fin 3`,
`spaceDeriv i ψ (t, x) = Dψ(t, x)(0, eᵢ)`, the Fréchet derivative of `ψ : ℝ × ℝ³ → ℝ` in the
direction of the `i`-th basis vector of `ℝ³`; `0` where `ψ` is not differentiable.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Section 2 (gradients in weak
form). -/
noncomputable def spaceDeriv (i : Fin 3) (ψ : ℝ × Space → ℝ) (z : ℝ × Space) : ℝ :=
  fderiv ℝ ψ z (0, EuclideanSpace.single i 1)

/-- **Interior test function.** `ψ : ℝ × ℝ³ → ℝ` is `C^∞`, compactly supported, with
`tsupport ψ ⊆ (0, T) × Ω`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Section 2 (distributional
derivatives on `Q`). -/
def IsInteriorTest (T : ℝ) (Ω : Set Space) (ψ : ℝ × Space → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 T ×ˢ Ω

/-- **Neumann test function.** `ψ : ℝ × ℝ³ → ℝ` is `C^∞`, compactly supported, with
`tsupport ψ ⊆ (0, T) × ℝ³`; its restriction to `Ω` need not vanish on `∂Ω`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Definition 2.1 (test functions
`v ∈ V = H¹(Ω)`). -/
def IsNeumannTest (T : ℝ) (ψ : ℝ × Space → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 T ×ˢ univ

/-- **Weak time derivative on the cylinder.** `u, g ∈ L²(Q)` and
`∬_Q u ∂ₜψ = -∬_Q g ψ` for every interior test function `ψ`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Definition 2.1, (2.3) (the space
`H¹(0, T; H)`). -/
def IsWeakTimeDeriv (T : ℝ) (Ω : Set Space) (u g : ℝ × Space → ℝ) : Prop :=
  MemLp u 2 (cylinder T Ω) ∧ MemLp g 2 (cylinder T Ω) ∧
    ∀ ψ, IsInteriorTest T Ω ψ →
      ∫ z, u z * timeDeriv ψ z ∂cylinder T Ω = -∫ z, g z * ψ z ∂cylinder T Ω

/-- **Weak spatial derivative on the cylinder.** For `i : Fin 3`, `u, g ∈ L²(Q)` and
`∬_Q u ∂ᵢψ = -∬_Q g ψ` for every interior test function `ψ`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Definition 2.1, (2.3)–(2.4)
(spatial derivatives). -/
def IsWeakSpaceDeriv (T : ℝ) (Ω : Set Space) (i : Fin 3) (u g : ℝ × Space → ℝ) : Prop :=
  MemLp u 2 (cylinder T Ω) ∧ MemLp g 2 (cylinder T Ω) ∧
    ∀ ψ, IsInteriorTest T Ω ψ →
      ∫ z, u z * spaceDeriv i ψ z ∂cylinder T Ω = -∫ z, g z * ψ z ∂cylinder T Ω

/-- **Spatial gradient on the cylinder.** For every `i : Fin 3`, `IsWeakSpaceDeriv T Ω i u (Du i)`:
`u, Du i ∈ L²(Q)` and `Du i` is a weak spatial derivative `∂ᵢu` on `Q`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Definition 2.1, (2.4) (the space
`L²(0, T; V)`). -/
def IsSpatialGradient (T : ℝ) (Ω : Set Space) (u : ℝ × Space → ℝ)
    (Du : Fin 3 → ℝ × Space → ℝ) : Prop :=
  ∀ i, IsWeakSpaceDeriv T Ω i u (Du i)

/-- **The class `L^∞(0, T; L²(Ω))`.** `u` is a.e. strongly measurable on `Q` and there is a
finite `M` with `∫_Ω |u(t, x)|² dx ≤ M` for almost every `t ∈ (0, T)`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Definition 2.1, (2.3)–(2.4). -/
def MemLinftyL2 (T : ℝ) (Ω : Set Space) (u : ℝ × Space → ℝ) : Prop :=
  AEStronglyMeasurable u (cylinder T Ω) ∧
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∫⁻ x in Ω, ‖u (t, x)‖ₑ ^ 2 ≤ M

/-- **The class `L²(0, T; W₀)` with Neumann condition.** `u` has spatial gradient `Du` on `Q`,
the weak derivatives `∂ⱼ(Du i) = D2u i j` lie in `L²(Q)`, and
`∬_Q (∑ᵢ D2u i i) ψ = -∬_Q ∑ᵢ Du i ∂ᵢψ` for every Neumann test function `ψ` (Green's formula
with zero normal derivative).

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equations (2.1) and (2.3)
(the space `L²(0, T; W₀)`). -/
def IsNeumannH2 (T : ℝ) (Ω : Set Space) (u : ℝ × Space → ℝ) (Du : Fin 3 → ℝ × Space → ℝ)
    (D2u : Fin 3 → Fin 3 → ℝ × Space → ℝ) : Prop :=
  IsSpatialGradient T Ω u Du ∧ (∀ i j, IsWeakSpaceDeriv T Ω j (Du i) (D2u i j)) ∧
    ∀ ψ, IsNeumannTest T ψ →
      ∫ z, (∑ i, D2u i i z) * ψ z ∂cylinder T Ω =
        -∫ z, ∑ i, Du i z * spaceDeriv i ψ z ∂cylinder T Ω

/-- **Continuous `L²(Ω)`-valued representative.** For every `t ∈ [0, T]` the slice
`u(t, ·)` lies in `L²(Ω)` and `‖u(s, ·) - u(t, ·)‖_{L²(Ω)} → 0` as `s → t` within `[0, T]`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), remark after Definition 2.1
(`φ ∈ C⁰([0, T]; V)` and `μ, σ ∈ C⁰([0, T]; H)`). -/
def IsL2ContinuousOn (T : ℝ) (Ω : Set Space) (u : ℝ × Space → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, MemLp (fun x => u (t, x)) 2 (volume.restrict Ω) ∧
    Tendsto (fun s => eLpNorm (fun x => u (s, x) - u (t, x)) 2 (volume.restrict Ω))
      (𝓝[Icc 0 T] t) (𝓝 0)

/-- **Subdifferential of the indicator of `[-1, 1]`.** `s ∈ ∂I_{[-1,1]}(r)` when
`r ∈ [-1, 1]` and `s (y - r) ≤ 0` for every `y ∈ [-1, 1]`, the subgradient inequality of the
indicator `I_{[-1,1]}` (`0` on `[-1, 1]`, `+∞` elsewhere).

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equations (1.10) and (1.11). -/
def MemObstacleSubdiff (r s : ℝ) : Prop :=
  r ∈ Icc (-1 : ℝ) 1 ∧ ∀ y ∈ Icc (-1 : ℝ) 1, s * (y - r) ≤ 0

/-- **The class `W₀ = {v ∈ H²(Ω) : ∂ₙv = 0}`.** `v ∈ L²(Ω)` has weak derivatives `Dv i` and
`∂ⱼ(Dv i) = D2v i j` in `L²(Ω)`, and `∫_Ω (∑ᵢ D2v i i) ψ = -∫_Ω ∑ᵢ Dv i ∂ᵢψ` for every
compactly supported `C^∞` function `ψ` on `ℝ³` (Green's formula with zero normal derivative).

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equation (2.1). -/
def MemNeumannH2On (Ω : Set Space) (v : Space → ℝ) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧
    ∃ (Dv : Fin 3 → Space → ℝ) (D2v : Fin 3 → Fin 3 → Space → ℝ),
      (∀ i, MemLp (Dv i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (Dv i)) ∧
      (∀ i j, MemLp (D2v i j) 2 (volume.restrict Ω) ∧
        IsWeakPartialDerivOn Ω j (Dv i) (D2v i j)) ∧
      ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x in Ω, (∑ i, D2v i i x) * ψ x = -∫ x in Ω, ∑ i, Dv i x * partialDeriv i ψ x

/-- **Data of the control problem.** The domain `Ω ⊆ ℝ³` and horizon `T`; the coefficients
`α, β, χ`; the proliferation function `P`, the truncation function `h` and the smooth part `F₂`
of the potential `I_{[-1,1]} + F₂`; the initial data `μ₀, φ₀, σ₀`; the control bounds
`uLo i ≤ uᵢ ≤ uHi i` (`i = 0` for `u₁`, `i = 1` for `u₂`); the cost weights `b₀, b₁, b₂`, the
sparsity weight `κ` and the targets `φ̂_Q`, `φ̂_Ω`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equations (1.1)–(1.6) and (2.2).
-/
structure Problem where
  /-- The spatial domain `Ω ⊆ ℝ³`. -/
  Ω : Set Space
  /-- The final time `T`. -/
  T : ℝ
  /-- The coefficient `α` of `∂ₜμ`. -/
  α : ℝ
  /-- The viscosity coefficient `β`. -/
  β : ℝ
  /-- The chemotactic sensitivity `χ`. -/
  χ : ℝ
  /-- The proliferation function `P`. -/
  P : ℝ → ℝ
  /-- The truncation function `h` multiplying the cytotoxic drug `u₁`. -/
  h : ℝ → ℝ
  /-- The smooth part `F₂` of the double-obstacle potential. -/
  F₂ : ℝ → ℝ
  /-- The initial chemical potential `μ₀`. -/
  μ₀ : Space → ℝ
  /-- The initial tumor fraction `φ₀`. -/
  φ₀ : Space → ℝ
  /-- The initial nutrient `σ₀`. -/
  σ₀ : Space → ℝ
  /-- The lower control bounds `u̲ᵢ`. -/
  uLo : Fin 2 → ℝ
  /-- The upper control bounds `ûᵢ`. -/
  uHi : Fin 2 → ℝ
  /-- The control-cost weight `b₀`. -/
  b₀ : ℝ
  /-- The weight `b₁` of the space-time tracking term. -/
  b₁ : ℝ
  /-- The weight `b₂` of the final-time tracking term. -/
  b₂ : ℝ
  /-- The sparsity weight `κ`. -/
  κ : ℝ
  /-- The space-time target `φ̂_Q`. -/
  φQ : ℝ × Space → ℝ
  /-- The final-time target `φ̂_Ω`. -/
  φΩ : Space → ℝ

/-- **State quadruple.** A chemical potential `μ`, tumor fraction `φ`, selection `ξ` and nutrient
`σ`, each a function of `(t, x)`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equations (1.2)–(1.6) and
(1.11). -/
structure State where
  /-- The chemical potential `μ`. -/
  μ : ℝ × Space → ℝ
  /-- The tumor fraction `φ`. -/
  φ : ℝ × Space → ℝ
  /-- The selection `ξ ∈ ∂I_{[-1,1]}(φ)`. -/
  ξ : ℝ × Space → ℝ
  /-- The nutrient concentration `σ`. -/
  σ : ℝ × Space → ℝ

/-- **Adjoint quadruple.** Adjoint variables `p, q, r` and a functional `Λ` evaluated on test
functions.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Theorem 5.2. -/
structure Adjoint where
  /-- The adjoint variable `p` of the chemical-potential equation. -/
  p : ℝ × Space → ℝ
  /-- The adjoint variable `q` of the phase equation. -/
  q : ℝ × Space → ℝ
  /-- The adjoint variable `r` of the nutrient equation. -/
  r : ℝ × Space → ℝ
  /-- The multiplier `Λ`, evaluated on test functions. -/
  Λ : (ℝ × Space → ℝ) → ℝ

namespace Problem

variable (D : Problem)

/-- **Hypotheses of the control problem.** `Ω` is a bounded connected open set of the form
`Ω = {ρ < 0}` for a `C^∞` function `ρ : ℝ³ → ℝ` with `Dρ ≠ 0` wherever `ρ = 0`;
`T > 0`; (A1) `α, β, χ > 0`; (A2) `F₂ ∈ C⁵` with Lipschitz `F₂'`; (A3) `P, h ∈ C³` are
nonnegative with `P, P', P'', P'''` and `h, h', h'', h'''` bounded; (A4) `u̲ᵢ < ûᵢ`; (C1)
`b₁, b₂, κ ≥ 0` and `b₀ > 0`; (C2) `φ̂_Ω ∈ L²(Ω)` and `φ̂_Q ∈ L²(Q)`; (2.14)
`μ₀, σ₀ ∈ H¹(Ω) ∩ L^∞(Ω)` and `φ₀ ∈ W₀`; (2.15) with `r_± = ±1`: `|φ₀| ≤ c` a.e. in `Ω` for
some `c < 1`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Section 1 (the domain),
Section 2, (A1)–(A4), (2.14), (2.15), and Section 4, (C1), (C2). -/
structure Assumptions : Prop where
  isOpen : IsOpen D.Ω
  isBounded : Bornology.IsBounded D.Ω
  isConnected : IsConnected D.Ω
  smoothBoundary : ∃ ρ : Space → ℝ, ContDiff ℝ ∞ ρ ∧ D.Ω = {x | ρ x < 0} ∧
    ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0
  T_pos : 0 < D.T
  α_pos : 0 < D.α
  β_pos : 0 < D.β
  χ_pos : 0 < D.χ
  F₂_contDiff : ContDiff ℝ 5 D.F₂
  F₂_deriv_lipschitz : ∃ L, LipschitzWith L (deriv D.F₂)
  P_contDiff : ContDiff ℝ 3 D.P
  P_bounded : ∀ k ≤ 3, ∃ C, ∀ y, |iteratedDeriv k D.P y| ≤ C
  P_nonneg : ∀ y, 0 ≤ D.P y
  h_contDiff : ContDiff ℝ 3 D.h
  h_bounded : ∀ k ≤ 3, ∃ C, ∀ y, |iteratedDeriv k D.h y| ≤ C
  h_nonneg : ∀ y, 0 ≤ D.h y
  uLo_lt_uHi : ∀ i, D.uLo i < D.uHi i
  b₀_pos : 0 < D.b₀
  b₁_nonneg : 0 ≤ D.b₁
  b₂_nonneg : 0 ≤ D.b₂
  κ_nonneg : 0 ≤ D.κ
  φΩ_memLp : MemLp D.φΩ 2 (volume.restrict D.Ω)
  φQ_memLp : MemLp D.φQ 2 (cylinder D.T D.Ω)
  μ₀_mem : MemH1On D.Ω D.μ₀ ∧ MemLp D.μ₀ ⊤ (volume.restrict D.Ω)
  σ₀_mem : MemH1On D.Ω D.σ₀ ∧ MemLp D.σ₀ ⊤ (volume.restrict D.Ω)
  φ₀_mem : MemNeumannH2On D.Ω D.φ₀
  φ₀_separated : ∃ c < 1, ∀ᵐ x ∂(volume.restrict D.Ω), |D.φ₀ x| ≤ c

/-- **Admissible controls.** Each component `u i` (`u₁ = u 0`, `u₂ = u 1`) is a.e. strongly
measurable on `Q` with `uLo i ≤ u i ≤ uHi i` a.e. in `Q`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equation (2.2). -/
def IsAdmissible (u : Fin 2 → ℝ × Space → ℝ) : Prop :=
  ∀ i, AEStronglyMeasurable (u i) (cylinder D.T D.Ω) ∧
    ∀ᵐ z ∂cylinder D.T D.Ω, u i z ∈ Icc (D.uLo i) (D.uHi i)

/-- **Weak solution of the state system with the double-obstacle potential.** Definition 2.1
with `F₁ = I_{[-1,1]}`: with witnesses `∂ₜφ = φt`, spatial gradients `Dμ, Dφ, Dσ` and second
derivatives `D2φ`,
`φ ∈ H¹(0, T; L²(Ω)) ∩ L^∞(0, T; H¹(Ω)) ∩ L²(0, T; W₀)` (2.3);
`μ, σ ∈ L^∞(0, T; L²(Ω)) ∩ L²(0, T; H¹(Ω))` (2.4); `ξ ∈ L²(Q)` (2.5); `μ, φ, σ` are
continuous into `L²(Ω)` on `[0, T]`;
`-∬ (αμ + φ) ∂ₜψ + ∬ ∇μ · ∇ψ = ∬ (P(φ)(σ + χ(1 - φ) - μ) - h(φ) u₁) ψ` (2.6);
`β ∂ₜφ - Δφ + ξ + F₂'(φ) = μ + χσ` and `ξ ∈ ∂I_{[-1,1]}(φ)` a.e. in `Q` (2.7);
`-∬ σ ∂ₜψ + ∬ ∇σ · ∇ψ = ∬ (χ ∇φ · ∇ψ - P(φ)(σ + χ(1 - φ) - μ) ψ + u₂ ψ)` (2.8), for every
Neumann test function `ψ`; and `μ(0) = μ₀`, `φ(0) = φ₀`, `σ(0) = σ₀` a.e. in `Ω` (2.9).
Here `Δφ = ∑ᵢ D2φ i i` and `F₂' = deriv F₂`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Definition 2.1. -/
def IsWeakState (u : Fin 2 → ℝ × Space → ℝ) (S : State) : Prop :=
  ∃ (φt : ℝ × Space → ℝ) (Dμ Dφ Dσ : Fin 3 → ℝ × Space → ℝ)
    (D2φ : Fin 3 → Fin 3 → ℝ × Space → ℝ),
    IsWeakTimeDeriv D.T D.Ω S.φ φt ∧ MemLinftyL2 D.T D.Ω S.φ ∧
    (∀ i, MemLinftyL2 D.T D.Ω (Dφ i)) ∧ IsNeumannH2 D.T D.Ω S.φ Dφ D2φ ∧
    MemLinftyL2 D.T D.Ω S.μ ∧ IsSpatialGradient D.T D.Ω S.μ Dμ ∧
    MemLinftyL2 D.T D.Ω S.σ ∧ IsSpatialGradient D.T D.Ω S.σ Dσ ∧
    MemLp S.ξ 2 (cylinder D.T D.Ω) ∧
    IsL2ContinuousOn D.T D.Ω S.μ ∧ IsL2ContinuousOn D.T D.Ω S.φ ∧
    IsL2ContinuousOn D.T D.Ω S.σ ∧
    (∀ ψ, IsNeumannTest D.T ψ →
      ∫ z, (-(D.α * S.μ z + S.φ z) * timeDeriv ψ z + ∑ i, Dμ i z * spaceDeriv i ψ z)
          ∂cylinder D.T D.Ω =
        ∫ z, (D.P (S.φ z) * (S.σ z + D.χ * (1 - S.φ z) - S.μ z) - D.h (S.φ z) * u 0 z) * ψ z
          ∂cylinder D.T D.Ω) ∧
    (∀ᵐ z ∂cylinder D.T D.Ω,
      D.β * φt z - ∑ i, D2φ i i z + S.ξ z + deriv D.F₂ (S.φ z) = S.μ z + D.χ * S.σ z ∧
        MemObstacleSubdiff (S.φ z) (S.ξ z)) ∧
    (∀ ψ, IsNeumannTest D.T ψ →
      ∫ z, (-S.σ z * timeDeriv ψ z + ∑ i, Dσ i z * spaceDeriv i ψ z) ∂cylinder D.T D.Ω =
        ∫ z, (D.χ * ∑ i, Dφ i z * spaceDeriv i ψ z -
            D.P (S.φ z) * (S.σ z + D.χ * (1 - S.φ z) - S.μ z) * ψ z + u 1 z * ψ z)
          ∂cylinder D.T D.Ω) ∧
    ∀ᵐ x ∂(volume.restrict D.Ω),
      S.μ (0, x) = D.μ₀ x ∧ S.φ (0, x) = D.φ₀ x ∧ S.σ (0, x) = D.σ₀ x

/-- **Sparsity functional.** `g(u) = g_T(u₁) + g_T(u₂)` with
`g_T(v) = ∫₀ᵀ ‖v(t, ·)‖_{L²(Ω)} dt` (`timeL1L2Norm`).

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equation (6.11). -/
noncomputable def sparsity (u : Fin 2 → ℝ × Space → ℝ) : ℝ :=
  timeL1L2Norm (volume.restrict (Ioo 0 D.T)) (volume.restrict D.Ω) (u 0) +
    timeL1L2Norm (volume.restrict (Ioo 0 D.T)) (volume.restrict D.Ω) (u 1)

/-- **Cost functional.** For a tumor fraction `φ` and a control `u`,
`J = (b₁/2) ∬_Q (φ - φ̂_Q)² + (b₂/2) ∫_Ω (φ(T, x) - φ̂_Ω(x))² dx + (b₀/2) ∬_Q (u₁² + u₂²) + κ g(u)`:
the cost (1.1) with the sparsity functional (6.11).

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equations (1.1) and (6.11).
-/
noncomputable def cost (φ : ℝ × Space → ℝ) (u : Fin 2 → ℝ × Space → ℝ) : ℝ :=
  D.b₁ / 2 * (∫ z, (φ z - D.φQ z) ^ 2 ∂cylinder D.T D.Ω) +
    D.b₂ / 2 * (∫ x in D.Ω, (φ (D.T, x) - D.φΩ x) ^ 2) +
    D.b₀ / 2 * (∫ z, (u 0 z ^ 2 + u 1 z ^ 2) ∂cylinder D.T D.Ω) + D.κ * D.sparsity u

/-- **Optimal control.** `u` is admissible with weak state `S`, and `J(S.φ, u) ≤ J(S'.φ, v)`
for every admissible `v` and every weak state `S'` of `v`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), problem (CP₀) of Section 4.
-/
def IsOptimalControl (u : Fin 2 → ℝ × Space → ℝ) (S : State) : Prop :=
  D.IsAdmissible u ∧ D.IsWeakState u S ∧
    ∀ v S', D.IsAdmissible v → D.IsWeakState v S' → D.cost S.φ u ≤ D.cost S'.φ v

/-- **Subgradient of the sparsity functional.** `l = (l₁, l₂)` with `lᵢ ∈ L²(Q)` and
`g(u) + ∬_Q ∑ᵢ lᵢ (vᵢ - uᵢ) ≤ g(v)` for every `v ∈ L²(Q)²`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), condition (C3) (the
subdifferential in `L²(Q)²`). -/
def IsSparsitySubgradient (u l : Fin 2 → ℝ × Space → ℝ) : Prop :=
  (∀ i, MemLp (l i) 2 (cylinder D.T D.Ω)) ∧
    ∀ v : Fin 2 → ℝ × Space → ℝ, (∀ i, MemLp (v i) 2 (cylinder D.T D.Ω)) →
      D.sparsity u + ∫ z, ∑ i, l i z * (v i z - u i z) ∂cylinder D.T D.Ω ≤ D.sparsity v

/-- **Variational inequality for the controls.** For a control `u`, a tumor fraction `φ`,
adjoint variables `p, r` and `l = (l₁, l₂)`,
`∬_Q (d + b₀ u + κ l) · (v - u) ≥ 0` for every admissible `v`, with `d = (-h(φ) p, r)`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equation (5.59). -/
def SatisfiesVI (u : Fin 2 → ℝ × Space → ℝ) (φ p r : ℝ × Space → ℝ)
    (l : Fin 2 → ℝ × Space → ℝ) : Prop :=
  ∀ v, D.IsAdmissible v →
    0 ≤ ∫ z, ((-D.h (φ z) * p z + D.b₀ * u 0 z + D.κ * l 0 z) * (v 0 z - u 0 z) +
      (r z + D.b₀ * u 1 z + D.κ * l 1 z) * (v 1 z - u 1 z)) ∂cylinder D.T D.Ω

/-- **Test function for the space `𝒬`.** `ψ : ℝ × ℝ³ → ℝ` is `C^∞`, compactly supported, and
`ψ(t, x) = 0` for `t ≤ 0`; the space is `𝒬 = {v ∈ H¹(0, T; L²(Ω)) ∩ L²(0, T; H¹(Ω)) : v(0) = 0}`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equation (5.31). -/
def IsQTest (ψ : ℝ × Space → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ t ≤ 0, ∀ x, ψ (t, x) = 0

/-- **Norm of `𝒬`.** `‖ψ‖_𝒬 = ‖ψ‖_{H¹(0,T;L²(Ω))} + ‖ψ‖_{L²(0,T;H¹(Ω))}`, that is
`‖ψ‖_𝒬 = (∬_Q ψ² + (∂ₜψ)²)^{1/2} + (∬_Q ψ² + ∑ᵢ (∂ᵢψ)²)^{1/2}`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equation (5.31) and Section 2
(norms of intersections of spaces). -/
noncomputable def qNorm (ψ : ℝ × Space → ℝ) : ℝ :=
  √(∫ z, (ψ z ^ 2 + timeDeriv ψ z ^ 2) ∂cylinder D.T D.Ω) +
    √(∫ z, (ψ z ^ 2 + ∑ i, spaceDeriv i ψ z ^ 2) ∂cylinder D.T D.Ω)

/-- **Limit adjoint system.** For a control `u` with state `S`, the quadruple `A = (p, q, r, Λ)`
satisfies, with witnesses `pt = ∂ₜp`, `rt = ∂ₜr`, gradients `Dp, Dq, Dr` and second derivatives
`D2p, D2r`: `p, r ∈ X = H¹(0, T; L²(Ω)) ∩ L^∞(0, T; H¹(Ω)) ∩ L²(0, T; W₀) ∩ L^∞(Q)`, continuous
into `L²(Ω)`; `q ∈ L^∞(0, T; L²(Ω)) ∩ L²(0, T; H¹(Ω))`; `|Λ ψ| ≤ C ‖ψ‖_𝒬` for some `C` and every
`𝒬`-test function `ψ`; for every `𝒬`-test function `ψ`, (5.54)
`Λ ψ = -∬ (p + βq) ∂ₜψ + b₂ ∫_Ω (φ(T) - φ̂_Ω) ψ(T) - ∬ ∇q · ∇ψ + χ ∬ ∇r · ∇ψ -`
`∬ F₂''(φ) q ψ - ∬ h'(φ) u₁ p ψ + ∬ P'(φ)(σ + χ(1 - φ) - μ)(p - r) ψ -`
`χ ∬ P(φ)(p - r) ψ + b₁ ∬ (φ - φ̂_Q) ψ`;
`∬ (-α ∂ₜp ψ + ∇p · ∇ψ - q ψ + P(φ)(p - r) ψ) = 0` (5.55) and
`∬ (-∂ₜr ψ + ∇r · ∇ψ - χ q ψ - P(φ)(p - r) ψ) = 0` (5.56) for every Neumann test function `ψ`;
and `α p(T) = 0`, `r(T) = 0` a.e. in `Ω` (5.57). Derivatives of `F₂, h, P` are `deriv`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Theorem 5.2 (i) and the
system (5.54)–(5.57). -/
def IsLimitAdjoint (u : Fin 2 → ℝ × Space → ℝ) (S : State) (A : Adjoint) : Prop :=
  ∃ (pt rt : ℝ × Space → ℝ) (Dp Dq Dr : Fin 3 → ℝ × Space → ℝ)
    (D2p D2r : Fin 3 → Fin 3 → ℝ × Space → ℝ),
    IsWeakTimeDeriv D.T D.Ω A.p pt ∧ MemLinftyL2 D.T D.Ω A.p ∧
    (∀ i, MemLinftyL2 D.T D.Ω (Dp i)) ∧ IsNeumannH2 D.T D.Ω A.p Dp D2p ∧
    MemLp A.p ⊤ (cylinder D.T D.Ω) ∧ IsL2ContinuousOn D.T D.Ω A.p ∧
    IsWeakTimeDeriv D.T D.Ω A.r rt ∧ MemLinftyL2 D.T D.Ω A.r ∧
    (∀ i, MemLinftyL2 D.T D.Ω (Dr i)) ∧ IsNeumannH2 D.T D.Ω A.r Dr D2r ∧
    MemLp A.r ⊤ (cylinder D.T D.Ω) ∧ IsL2ContinuousOn D.T D.Ω A.r ∧
    MemLinftyL2 D.T D.Ω A.q ∧ IsSpatialGradient D.T D.Ω A.q Dq ∧
    (∃ C : ℝ, ∀ ψ, IsQTest ψ → |A.Λ ψ| ≤ C * D.qNorm ψ) ∧
    (∀ ψ, IsQTest ψ → A.Λ ψ =
      -(∫ z, (A.p z + D.β * A.q z) * timeDeriv ψ z ∂cylinder D.T D.Ω) +
        D.b₂ * (∫ x in D.Ω, (S.φ (D.T, x) - D.φΩ x) * ψ (D.T, x)) -
        (∫ z, ∑ i, Dq i z * spaceDeriv i ψ z ∂cylinder D.T D.Ω) +
        D.χ * (∫ z, ∑ i, Dr i z * spaceDeriv i ψ z ∂cylinder D.T D.Ω) -
        (∫ z, deriv (deriv D.F₂) (S.φ z) * A.q z * ψ z ∂cylinder D.T D.Ω) -
        (∫ z, deriv D.h (S.φ z) * u 0 z * A.p z * ψ z ∂cylinder D.T D.Ω) +
        (∫ z, deriv D.P (S.φ z) * (S.σ z + D.χ * (1 - S.φ z) - S.μ z) * (A.p z - A.r z) * ψ z
          ∂cylinder D.T D.Ω) -
        D.χ * (∫ z, D.P (S.φ z) * (A.p z - A.r z) * ψ z ∂cylinder D.T D.Ω) +
        D.b₁ * (∫ z, (S.φ z - D.φQ z) * ψ z ∂cylinder D.T D.Ω)) ∧
    (∀ ψ, IsNeumannTest D.T ψ →
      ∫ z, (-D.α * pt z * ψ z + ∑ i, Dp i z * spaceDeriv i ψ z - A.q z * ψ z +
          D.P (S.φ z) * (A.p z - A.r z) * ψ z) ∂cylinder D.T D.Ω = 0) ∧
    (∀ ψ, IsNeumannTest D.T ψ →
      ∫ z, (-rt z * ψ z + ∑ i, Dr i z * spaceDeriv i ψ z - D.χ * A.q z * ψ z -
          D.P (S.φ z) * (A.p z - A.r z) * ψ z) ∂cylinder D.T D.Ω = 0) ∧
    ∀ᵐ x ∂(volume.restrict D.Ω), D.α * A.p (D.T, x) = 0 ∧ A.r (D.T, x) = 0

end Problem

private theorem isFiniteMeasure_restrict_of_isBounded {Ω : Set Space}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne

private theorem cylinder_sparsity_split (D : Problem) {u l : Fin 2 → ℝ × Space → ℝ}
    (hu : ∀ i, MemLp (u i) 2 (cylinder D.T D.Ω)) (hl : D.IsSparsitySubgradient u l) (i : Fin 2) :
    IsTimeL1L2Subgradient (volume.restrict (Ioo 0 D.T)) (volume.restrict D.Ω) (u i) (l i) := by
  refine ⟨hl.1 i, fun w hw => ?_⟩
  have hv : ∀ j, MemLp (Function.update u i w j) 2 (cylinder D.T D.Ω) := by
    intro j
    by_cases h : j = i
    · subst h; simpa using hw
    · simpa [h] using hu j
  have key := hl.2 _ hv
  have hsum : ∫ z, ∑ j, l j z * (Function.update u i w j z - u j z) ∂cylinder D.T D.Ω =
      ∫ z, l i z * (w z - u i z) ∂cylinder D.T D.Ω := by
    congr 1
    funext z
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp
  have hsp : D.sparsity (Function.update u i w) = D.sparsity u -
      timeL1L2Norm (volume.restrict (Ioo 0 D.T)) (volume.restrict D.Ω) (u i) +
      timeL1L2Norm (volume.restrict (Ioo 0 D.T)) (volume.restrict D.Ω) w := by
    fin_cases i
    · simp [Problem.sparsity]; ring
    · simp [Problem.sparsity]
  rw [hsum, hsp] at key
  change timeL1L2Norm _ _ (u i) + ∫ z, l i z * (w z - u i z) ∂cylinder D.T D.Ω ≤ _
  linarith

/-- **Directional sparsity in time from the variational inequality.** Let `Ω ⊆ ℝ³` be bounded
and `T : ℝ`, let `b₀ > 0`, `κ ≥ 0` and `u̲ᵢ < 0 < ûᵢ` for `i = 1, 2`. Let `u` be an admissible
control, `φ` a function on `Q`, `p, r` functions on `Q` with `h(φ) p ∈ L²(Q)` and `r ∈ L²(Q)`,
and `l ∈ ∂g(u)` in `L²(Q)²`, and suppose the variational inequality (5.59)
`∬_Q (d + b₀ u + κ l) · (v - u) ≥ 0` holds for every admissible `v`, with `d = (-h(φ) p, r)`.
Then for almost every `t ∈ (0, T)`,
`‖u₁(t, ·)‖_{L²(Ω)} = 0 ↔ ‖h(φ(t, ·)) p(t, ·)‖_{L²(Ω)} ≤ κ` and
`‖u₂(t, ·)‖_{L²(Ω)} = 0 ↔ ‖r(t, ·)‖_{L²(Ω)} ≤ κ`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Theorem 6.3, equations
(6.15)–(6.16), from (5.59) and Lemma 6.2. -/
theorem ae_sliceNorm_eq_zero_iff_of_variationalInequality (D : Problem)
    (hΩ : Bornology.IsBounded D.Ω) (hb₀ : 0 < D.b₀) (hκ : 0 ≤ D.κ)
    (hsign : ∀ i, D.uLo i < 0 ∧ 0 < D.uHi i) {u l : Fin 2 → ℝ × Space → ℝ}
    {φ p r : ℝ × Space → ℝ} (hu : D.IsAdmissible u)
    (hhp : MemLp (fun z => D.h (φ z) * p z) 2 (cylinder D.T D.Ω))
    (hr : MemLp r 2 (cylinder D.T D.Ω)) (hl : D.IsSparsitySubgradient u l)
    (hvi : D.SatisfiesVI u φ p r l) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 D.T)),
      (sliceNorm (volume.restrict D.Ω) (u 0) t = 0 ↔
        sliceNorm (volume.restrict D.Ω) (fun z => D.h (φ z) * p z) t ≤ D.κ) ∧
      (sliceNorm (volume.restrict D.Ω) (u 1) t = 0 ↔
        sliceNorm (volume.restrict D.Ω) r t ≤ D.κ) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have hcyl : IsFiniteMeasure (cylinder D.T D.Ω) := by unfold cylinder; infer_instance
  have hu2 : ∀ i, MemLp (u i) 2 (cylinder D.T D.Ω) := fun i =>
    MemLp.of_bound (hu i).1 (max |D.uLo i| |D.uHi i|) ((hu i).2.mono fun z hz => by
      rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hz.1 hz.2)
  have hsub := cylinder_sparsity_split D hu2 hl
  -- the variational inequality for one component, the other held at its optimal value
  have hadm : ∀ (i : Fin 2) (w : ℝ × Space → ℝ), AEStronglyMeasurable w (cylinder D.T D.Ω) →
      (∀ᵐ z ∂cylinder D.T D.Ω, w z ∈ Icc (D.uLo i) (D.uHi i)) →
      D.IsAdmissible (Function.update u i w) := by
    intro i w hw hwb j
    by_cases h : j = i
    · subst h; rw [Function.update_self]; exact ⟨hw, hwb⟩
    · rw [Function.update_of_ne h]; exact hu j
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h0 := ae_sliceNorm_eq_zero_iff (hsign 0).1 (hsign 0).2 hb₀ hκ
    (d := fun z => -(D.h (φ z) * p z)) hhp.neg (hu 0).1 (hu 0).2 (hsub 0)
    (fun w hw hwb => by
      have := hvi _ (hadm 0 w hw hwb)
      convert this using 2
      funext z
      simp only [Function.update_self, Function.update_of_ne h10, sub_self, mul_zero, add_zero]
      ring)
  have h1 := ae_sliceNorm_eq_zero_iff (hsign 1).1 (hsign 1).2 hb₀ hκ hr (hu 1).1 (hu 1).2
    (hsub 1)
    (fun w hw hwb => by
      have := hvi _ (hadm 1 w hw hwb)
      convert this using 2
      funext z
      simp only [Function.update_self, Function.update_of_ne h10.symm, sub_self, mul_zero,
        zero_add]
      ring)
  filter_upwards [h0, h1] with t ht0 ht1
  refine ⟨?_, ht1⟩
  have : sliceNorm (volume.restrict D.Ω) (fun z => -(D.h (φ z) * p z)) t =
      sliceNorm (volume.restrict D.Ω) (fun z => D.h (φ z) * p z) t := by
    simp [sliceNorm]
  rw [← this]
  exact ht0

end Domains.Biology.CancerGenomics.DoubleObstaclePhaseField

end
