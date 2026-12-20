/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain

/-!
# Well-posedness, optimal controls and the minimum principle for Fokker–Planck SIR control

Parkinson and Roy's results on the Fokker–Planck control problem of
`Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl`, on a bounded Lipschitz domain
`Ω ⊆ ℝ²`: for a bounded measurable control the state system has a unique weak solution in
`L²(0, T; H¹(Ω)) ∩ C([0, T]; L²(Ω))`, nonnegative for a nonnegative initial density
(Proposition 2.1); the cost has a minimizer over the admissible controls (Theorem 3.1); and an
optimal control minimizes the Pontryagin Hamiltonian at almost every time (Theorem 3.2).
Conservation of mass is
`MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal.integral_eq_integral_initial`, and the unit
`L¹` norm of nonnegative states is
`Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl.integral_abs_eq_one_of_nonneg`.

All statements take squared noise intensities `σⱼ²(x, w)` that are jointly twice continuously
differentiable in `(x, w)`, and a constant `c > 0` with `σⱼ² ≥ c` on `Ω` at the control values in
use. The existence of optimal controls and the minimum principle take bounds `ub i ≥ 0`, a cost `ℓ`
continuous on the control box (and convex for Theorem 3.1), and bounded measurable penalties `K`,
`G`. The minimum
principle is stated for squared noise intensities that do not depend on the control value, and
for an optimal control each of whose components has total variation at most `M - 2 ub i` on
`[0, T]`. The statements do not assume that `Ω` is positively invariant for the stochastic
system.

## References

* C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
  arXiv:2601.20181 (2026): Section 2 (the Fokker–Planck equation (6), Proposition 2.1, the
  admissible controls (10) and the cost (12)) and Section 3 (Theorem 3.1, the adjoint equation
  (17), Proposition 3.1, the Hamiltonian (18) and Theorem 3.2, (19)). Published in *Journal of
  Mathematical Biology* 93 (2026) 47, <https://doi.org/10.1007/s00285-026-02462-7>.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl

@[expose] public section

namespace WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted

/-- **Existence, uniqueness and nonnegativity of the state** (Parkinson and Roy,
Proposition 2.1). Let `Ω ⊆ ℝ²` be a bounded Lipschitz domain (`IsBoundedLipschitzDomain`), let
`T > 0`, let the squared noise intensities `σsq` be jointly twice continuously differentiable in
`(x, w)` (`ContDiff ℝ 2` for each component), let `c > 0`, let `U` be a control whose components
are almost everywhere strongly measurable on `(0, T)`, with `|U t i| ≤ C` for `t ∈ [0, T]` and
`σⱼ²(x, U(t)) ≥ c` for `x ∈ Ω`, `t ∈ [0, T]` and every `j`, and let `f₀ ∈ L²(Ω)`. Then the
Fokker–Planck system for `U` has a weak solution `f` (`IsStateSolution`), with `f(t) ≥ 0` almost
everywhere in `Ω` for every `t ∈ [0, T]` when `f₀ ≥ 0` almost everywhere in `Ω`, and every weak
solution `g` for the same data has `g(t) = f(t)` almost everywhere in `Ω` for every
`t ∈ [0, T]`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 2, Proposition 2.1. -/
public theorem_wanted existsUnique_stateSolution (P : Params)
    {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} {Ω : Set (E 2)} {T c C : ℝ} {U : ℝ → Fin 3 → ℝ}
    {f₀ : E 2 → ℝ} (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (hσ : ∀ j, ContDiff ℝ 2 fun p : E 2 × (Fin 3 → ℝ) => σsq p.1 p.2 j) (hc : 0 < c)
    (hUm : ∀ i, AEStronglyMeasurable (fun t => U t i) (volume.restrict (Ioo 0 T)))
    (hUb : ∀ t ∈ Icc 0 T, ∀ i, |U t i| ≤ C)
    (hell : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∀ j, c ≤ σsq x (U t) j)
    (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) :
    ∃ f : ℝ → E 2 → ℝ, IsStateSolution P σsq Ω T U f₀ f ∧
      ((∀ᵐ x ∂volume.restrict Ω, 0 ≤ f₀ x) →
        ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f t x) ∧
      ∀ g : ℝ → E 2 → ℝ, IsStateSolution P σsq Ω T U f₀ g →
        ∀ t ∈ Icc 0 T, g t =ᵐ[volume.restrict Ω] f t

/-- **Existence of an optimal control** (Parkinson and Roy, Theorem 3.1). Let `Ω ⊆ ℝ²` be a
bounded Lipschitz domain (`IsBoundedLipschitzDomain`), let `T > 0`, let the squared noise
intensities `σsq` be jointly twice continuously differentiable in `(x, w)` with `σⱼ²(x, w) ≥ c`
for some `c > 0`, every `x ∈ Ω`, every `w ∈ controlBox ub` and every `j`, let `ub i ≥ 0` for
every `i`, let the intervention cost `ℓ` be continuous and convex on `controlBox ub`, let the
penalties `K` and `G` be measurable with `|K| ≤ C_K` and `|G| ≤ C_G`, and let `f₀ ∈ L²(Ω)`. Then
there are an admissible control `U* ∈ admissibleControls T ub M` and a weak solution `f*` of the
Fokker–Planck system for `U*` (`IsStateSolution`) such that `J(f*, U*) ≤ J(g, U)` (`cost`) for
every `U ∈ admissibleControls T ub M` and every weak solution `g` of the Fokker–Planck system for
`U`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 3, Theorem 3.1, with the admissible controls (10) and the cost
(12). -/
public theorem_wanted exists_optimalControl (P : Params)
    {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} {Ω : Set (E 2)} {T c M CK CG : ℝ}
    {ub : Fin 3 → ℝ} {ℓ : (Fin 3 → ℝ) → ℝ} {K : E 2 → ℝ} {G : ℝ → E 2 → ℝ} {f₀ : E 2 → ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (hσ : ∀ j, ContDiff ℝ 2 fun p : E 2 × (Fin 3 → ℝ) => σsq p.1 p.2 j) (hc : 0 < c)
    (hell : ∀ x ∈ Ω, ∀ w ∈ controlBox ub, ∀ j, c ≤ σsq x w j) (hub : ∀ i, 0 ≤ ub i)
    (hℓc : ContinuousOn ℓ (controlBox ub)) (hℓv : ConvexOn ℝ (controlBox ub) ℓ)
    (hK : Measurable K) (hKb : ∀ x, |K x| ≤ CK) (hG : Measurable (Function.uncurry G))
    (hGb : ∀ t x, |G t x| ≤ CG) (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) :
    ∃ Us ∈ admissibleControls T ub M, ∃ fs : ℝ → E 2 → ℝ, IsStateSolution P σsq Ω T Us f₀ fs ∧
      ∀ U ∈ admissibleControls T ub M, ∀ g : ℝ → E 2 → ℝ, IsStateSolution P σsq Ω T U f₀ g →
        cost ℓ K G Ω T fs Us ≤ cost ℓ K G Ω T g U

/-- **Pontryagin minimum principle** (Parkinson and Roy, Theorem 3.2). Let `Ω ⊆ ℝ²` be a bounded
Lipschitz domain (`IsBoundedLipschitzDomain`), let `T > 0`, let the squared noise intensities
`σsq` be jointly twice continuously differentiable in `(x, w)`, independent of the control value
(`σsq x w = σsq x w'`), with `σⱼ²(x, w) ≥ c` for some `c > 0`, every `x ∈ Ω`, every
`w ∈ controlBox ub` and every `j`, let `ub i ≥ 0` for every `i`, let the intervention cost `ℓ` be
continuous on `controlBox ub`, let the penalties `K` and `G` be measurable with `|K| ≤ C_K` and
`|G| ≤ C_G`, and let `f₀ ∈ L²(Ω)`. Let `U* ∈ admissibleControls T ub M` be a control with
`TV(U*ᵢ) + 2 ub i ≤ M` on `[0, T]` for every `i`, let `f*` be a weak solution of the Fokker–Planck
system for `U*` (`IsStateSolution`) with `J(f*, U*) ≤ J(g, U)` (`cost`) for every
`U ∈ admissibleControls T ub M` and every weak solution `g` for `U`, and let `q` be a weak
solution of the adjoint equation for `U*`, `K` and `G` with fields `Dq`, `D2q`
(`IsAdjointSolution`). Then for almost every `t ∈ (0, T)`,
`H(t, f*(t), q(t), U*(t)) ≤ H(t, f*(t), q(t), w)` (`hamiltonian`) for every `w ∈ controlBox ub`.

Source: C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics",
arXiv:2601.20181, Section 3, Theorem 3.2, (19), with the adjoint equation (17) and the
Hamiltonian (18). -/
public theorem_wanted hamiltonian_le_of_optimal (P : Params)
    {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} {Ω : Set (E 2)} {T c M CK CG : ℝ}
    {ub : Fin 3 → ℝ} {ℓ : (Fin 3 → ℝ) → ℝ} {K : E 2 → ℝ} {G : ℝ → E 2 → ℝ} {f₀ : E 2 → ℝ}
    {Us : ℝ → Fin 3 → ℝ} {fs q : ℝ → E 2 → ℝ} {Dq D2q : Fin 2 → ℝ → E 2 → ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (hσ : ∀ j, ContDiff ℝ 2 fun p : E 2 × (Fin 3 → ℝ) => σsq p.1 p.2 j)
    (hσw : ∀ x w w', σsq x w = σsq x w') (hc : 0 < c)
    (hell : ∀ x ∈ Ω, ∀ w ∈ controlBox ub, ∀ j, c ≤ σsq x w j) (hub : ∀ i, 0 ≤ ub i)
    (hℓc : ContinuousOn ℓ (controlBox ub)) (hK : Measurable K) (hKb : ∀ x, |K x| ≤ CK)
    (hG : Measurable (Function.uncurry G)) (hGb : ∀ t x, |G t x| ≤ CG)
    (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) (hUs : Us ∈ admissibleControls T ub M)
    (hslack : ∀ i, eVariationOn (fun t => Us t i) (Icc 0 T) + ENNReal.ofReal (2 * ub i) ≤
      ENNReal.ofReal M)
    (hfs : IsStateSolution P σsq Ω T Us f₀ fs)
    (hopt : ∀ U ∈ admissibleControls T ub M, ∀ g : ℝ → E 2 → ℝ,
      IsStateSolution P σsq Ω T U f₀ g → cost ℓ K G Ω T fs Us ≤ cost ℓ K G Ω T g U)
    (hq : IsAdjointSolution P σsq Ω T Us K G q Dq D2q) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w ∈ controlBox ub,
      hamiltonian P σsq ℓ Ω (fs t) (fun j => Dq j t) (fun j => D2q j t) (Us t) ≤
        hamiltonian P σsq ℓ Ω (fs t) (fun j => Dq j t) (fun j => D2q j t) w

end WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted
