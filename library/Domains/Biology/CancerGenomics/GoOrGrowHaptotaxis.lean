/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A go-or-grow tumour invasion model with haptotaxis and repellence

Migrating tumour cells `m`, proliferating tumour cells `p` and tissue `v` on a bounded domain
`Ω ⊆ ℝⁿ` with smooth boundary evolve by

* `∂ₜm = ∇·(D(m,p,v)∇m) - ∇·(c₁ v/(1+v) m∇v) + ∇·(c₂ m∇p) + λp - γm`,
* `∂ₜp = μp(1 - (m+p) - η₁v) - λp + γm`,
* `∂ₜv = -αmv - βpv + μ_v v(1-v)`,

with no-flux boundary conditions. The regularized problem adds `-ε m^θ`, `εΔp` and `εΔv` and
imposes homogeneous Neumann conditions on all three components.

This module defines the domain, the parameters, the diffusivity assumption, the initial data
and their regular approximations, the weak solutions of the original problem, the classical
solutions of the regularized problem, and the bounds `A`, `L`, `B` on the regularized solutions.
It proves the elementary inequalities behind these bounds: the reaction terms for `p` and `v`
are nonpositive at `A` and `L`, and a mass that obeys the integrated switching balance stays
below `B`. It also proves that the mass of a regularized solution tends to its initial mass as
`t → 0⁺`, and compares that mass, for small times, with the level `max {∫ m₀, λA|Ω|/γ}`.

## Notation

`λ` is written `lam` and `μ_v` is written `μv`. The bounded domain is the sublevel set
`{ρ < 0}` of a defining function `ρ`, and normal derivatives are taken along `∇ρ`.

## References

* N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple taxis:
  tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
  repellence", arXiv:2005.01444 (2020), Section 3: system (3.1)–(3.3), hypotheses (3.4) and
  (3.5), Definition 3.1, Theorem 3.2, the regularized problem (3.9)–(3.11), Lemma 3.3 and
  Lemma 3.4 with the bounds (3.13)–(3.15).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn MemH1On)

variable {n : ℕ}

/-- **Bounded domain with smooth boundary.** For `Ω ⊆ ℝⁿ` and `ρ : ℝⁿ → ℝ`, `ρ` is a defining
function of the bounded smooth domain `Ω` when `ρ` is `C^∞`, `Ω = {x | ρ x < 0}`, the derivative
of `ρ` is nonzero at every point where `ρ = 0`, and `Ω` is bounded and connected.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the hypothesis on `Ω` after (3.3). -/
def IsSmoothBoundedDomain (Ω : Set (E n)) (ρ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ Ω = {x | ρ x < 0} ∧ (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧
    Bornology.IsBounded Ω ∧ IsConnected Ω

/-- **Normal derivative along a defining function.** For `Ω ⊆ ℝⁿ`, `ρ, f : ℝⁿ → ℝ` and
`x ∈ ℝⁿ`, the value is `Df(x)(∇ρ(x))`: the derivative of `f` at `x` within `closure Ω`, applied
to the gradient of `ρ` at `x`. The outward unit normal on the frontier of `Ω` is taken to be
`ν = ∇ρ / |∇ρ|`, and a homogeneous Neumann condition `∂_ν f = 0` is written as this value being
`0` at every frontier point.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the Neumann conditions in (3.9) and (3.10). -/
noncomputable def normalDeriv (Ω : Set (E n)) (ρ f : E n → ℝ) (x : E n) : ℝ :=
  fderivWithin ℝ f (closure Ω) x (gradient ρ x)

/-- **Parameters of the go-or-grow model.** The haptotactic sensitivity `c₁`, the repellence
sensitivity `c₂`, the switching rates `lam` (`λ`, from proliferating to migrating) and `γ` (from
migrating to proliferating), the proliferation rate `μ`, the weight `η₁` of tissue in the
proliferation term, the tissue growth rate `μv` (`μ_v`) and the tissue degradation rates `α` (by
migrating cells) and `β` (by proliferating cells), all positive.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, system (3.1) and the parameter list after
(3.5). -/
structure Parameters where
  /-- The haptotactic sensitivity `c₁`. -/
  c₁ : ℝ
  /-- The repellence sensitivity `c₂`. -/
  c₂ : ℝ
  /-- The switching rate `λ` from proliferating to migrating cells. -/
  lam : ℝ
  /-- The switching rate `γ` from migrating to proliferating cells. -/
  γ : ℝ
  /-- The proliferation rate `μ`. -/
  μ : ℝ
  /-- The weight `η₁` of tissue in the proliferation term. -/
  η₁ : ℝ
  /-- The tissue growth rate `μ_v`. -/
  μv : ℝ
  /-- The tissue degradation rate `α` by migrating cells. -/
  α : ℝ
  /-- The tissue degradation rate `β` by proliferating cells. -/
  β : ℝ
  c₁_pos : 0 < c₁
  c₂_pos : 0 < c₂
  lam_pos : 0 < lam
  γ_pos : 0 < γ
  μ_pos : 0 < μ
  η₁_pos : 0 < η₁
  μv_pos : 0 < μv
  α_pos : 0 < α
  β_pos : 0 < β

/-- **Diffusivity assumption (3.5).** A diffusivity `D(m, p, v)` satisfies the assumption when
`(m, p, v) ↦ D m p v` is `C³` on `[0, ∞)³` and, for all `A > 0` and `L > 0`, it lies in
`W^{2,∞}` of the slab `S = [0, ∞) × [0, A] × [0, L]` and there are constants `C₁ > 0`, `C₂ > 0`
with `C₂ ≤ D m p v ≤ C₁` on `S`. Membership in `W^{2,∞}(S)` is written as boundedness on `S` of
the iterated derivatives of orders `0`, `1` and `2` within `[0, ∞)³`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, assumption (3.5). -/
def DiffusivityAssumption (D : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ => D q.1 q.2.1 q.2.2) (Ici 0 ×ˢ (Ici 0 ×ˢ Ici 0)) ∧
  ∀ A L : ℝ, 0 < A → 0 < L →
    (∀ k : ℕ, k ≤ 2 → ∃ K : ℝ, ∀ q ∈ Ici (0 : ℝ) ×ˢ (Icc 0 A ×ˢ Icc 0 L),
      ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ × ℝ => D q.1 q.2.1 q.2.2)
        (Ici 0 ×ˢ (Ici 0 ×ˢ Ici 0)) q‖ ≤ K) ∧
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ m p v : ℝ, 0 ≤ m → p ∈ Icc 0 A → v ∈ Icc 0 L →
      C₂ ≤ D m p v ∧ D m p v ≤ C₁

/-- **Initial data (3.4).** Functions `m₀`, `p₀`, `v₀ : ℝⁿ → ℝ` are initial data on `Ω` when all
three are continuous and nonnegative on `closure Ω` and `p₀`, `v₀` lie in
`W^{1,2}(Ω) = H¹(Ω)` (`MemH1On`).

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, hypothesis (3.4). -/
def InitialData (Ω : Set (E n)) (m₀ p₀ v₀ : E n → ℝ) : Prop :=
  ContinuousOn m₀ (closure Ω) ∧ ContinuousOn p₀ (closure Ω) ∧ ContinuousOn v₀ (closure Ω) ∧
    MemH1On Ω p₀ ∧ MemH1On Ω v₀ ∧ ∀ x ∈ closure Ω, 0 ≤ m₀ x ∧ 0 ≤ p₀ x ∧ 0 ≤ v₀ x

/-- **Convergence in `W^{1,2}(Ω)` as `ε → 0⁺`.** A family `uε : ℝ → ℝⁿ → ℝ` converges to
`u : ℝⁿ → ℝ` in `W^{1,2}(Ω)` when `u ∈ L²(Ω)`, there are weak partial derivatives `Gᵢ ∈ L²(Ω)`
of `u` on `Ω`, and, as `ε → 0⁺`, `‖uε ε - u‖_{L²(Ω)} → 0` and `‖∂ᵢ(uε ε) - Gᵢ‖_{L²(Ω)} → 0` for
every `i`, where `∂ᵢ(uε ε)` is the classical partial derivative (`partialDeriv`).

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the convergence (3.11) in `W^{1,2}(Ω)`. -/
def TendstoW12 (Ω : Set (E n)) (uε : ℝ → E n → ℝ) (u : E n → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  ∃ G : Fin n → E n → ℝ,
    (∀ i, MemLp (G i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (G i)) ∧
    Tendsto (fun ε => eLpNorm (fun x => uε ε x - u x) 2 (volume.restrict Ω)) (𝓝[>] 0)
      (𝓝 0) ∧
    ∀ i, Tendsto (fun ε => eLpNorm (fun x => partialDeriv i (uε ε) x - G i x) 2
      (volume.restrict Ω)) (𝓝[>] 0) (𝓝 0)

/-- **Approximating initial data (3.10)–(3.11).** Families `m₀ε`, `p₀ε`, `v₀ε : ℝ → ℝⁿ → ℝ`
approximate `(m₀, p₀, v₀)` on `Ω` with defining function `ρ` when, for every `ε ∈ (0, 1)`, the
functions `m₀ε ε`, `p₀ε ε`, `v₀ε ε` are `C³` on `closure Ω`, positive on `closure Ω`, and have
zero normal derivative (`normalDeriv`) at every frontier point of `Ω`; and when, as `ε → 0⁺`,
all three converge uniformly on `closure Ω` to `m₀`, `p₀`, `v₀`, and `p₀ε ε → p₀` and
`v₀ε ε → v₀` in `W^{1,2}(Ω)` (`TendstoW12`).

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, (3.10) and (3.11). -/
def ApproxData (Ω : Set (E n)) (ρ : E n → ℝ) (m₀ p₀ v₀ : E n → ℝ)
    (m₀ε p₀ε v₀ε : ℝ → E n → ℝ) : Prop :=
  (∀ ε ∈ Ioo (0 : ℝ) 1, ContDiffOn ℝ 3 (m₀ε ε) (closure Ω) ∧
      ContDiffOn ℝ 3 (p₀ε ε) (closure Ω) ∧ ContDiffOn ℝ 3 (v₀ε ε) (closure Ω) ∧
      (∀ x ∈ closure Ω, 0 < m₀ε ε x ∧ 0 < p₀ε ε x ∧ 0 < v₀ε ε x) ∧
      ∀ x ∈ frontier Ω, normalDeriv Ω ρ (m₀ε ε) x = 0 ∧ normalDeriv Ω ρ (p₀ε ε) x = 0 ∧
        normalDeriv Ω ρ (v₀ε ε) x = 0) ∧
    TendstoUniformlyOn m₀ε m₀ (𝓝[>] 0) (closure Ω) ∧
    TendstoUniformlyOn p₀ε p₀ (𝓝[>] 0) (closure Ω) ∧
    TendstoUniformlyOn v₀ε v₀ (𝓝[>] 0) (closure Ω) ∧
    TendstoW12 Ω p₀ε p₀ ∧ TendstoW12 Ω v₀ε v₀

/-- **Supremum of an approximating family.** For `Ω ⊆ ℝⁿ` and `f : ℝ → ℝⁿ → ℝ`, the supremum of
the values `f ε x` over `ε ∈ (0, 1)` and `x ∈ Ω`; by Lean's convention for `sSup` on `ℝ` it is
`0` when this set of values is empty or not bounded above.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the suprema in (3.13) and (3.14). -/
noncomputable def initialSup (Ω : Set (E n)) (f : ℝ → E n → ℝ) : ℝ :=
  sSup {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ω, f ε x = y}

/-- **Supremum of approximating masses.** For `Ω ⊆ ℝⁿ` and `f : ℝ → ℝⁿ → ℝ`, the supremum of
`∫_Ω f ε` over `ε ∈ (0, 1)`; by Lean's convention for `sSup` on `ℝ` it is `0` when this set is
not bounded above.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the supremum in (3.15). -/
noncomputable def initialMassSup (Ω : Set (E n)) (f : ℝ → E n → ℝ) : ℝ :=
  sSup {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∫ x in Ω, f ε x = y}

/-- **The bound `A` on proliferating cells.** For parameters `P` and an approximating family
`p₀ε`, `A = max {initialSup Ω p₀ε, 1 - λ/μ, γ/μ}`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the definition of `A` in (3.13). -/
noncomputable def pBound (P : Parameters) (Ω : Set (E n)) (p₀ε : ℝ → E n → ℝ) : ℝ :=
  max (max (initialSup Ω p₀ε) (1 - P.lam / P.μ)) (P.γ / P.μ)

/-- **The bound `L` on tissue.** For an approximating family `v₀ε`,
`L = max {initialSup Ω v₀ε, 1}`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the definition of `L` in (3.14). -/
noncomputable def vBound (Ω : Set (E n)) (v₀ε : ℝ → E n → ℝ) : ℝ :=
  max (initialSup Ω v₀ε) 1

/-- **The mass bound `B` on migrating cells.** For parameters `P` and approximating families
`p₀ε`, `m₀ε`, `B = max {initialMassSup Ω m₀ε, λ A |Ω| / γ}` with `A = pBound P Ω p₀ε` and
`|Ω| = (volume Ω).toReal`, the Lebesgue measure of `Ω` as a real number (`0` if it is infinite).

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the definition of `B` in (3.15). -/
noncomputable def massBound (P : Parameters) (Ω : Set (E n)) (p₀ε m₀ε : ℝ → E n → ℝ) : ℝ :=
  max (initialMassSup Ω m₀ε) (P.lam * pBound P Ω p₀ε * (volume Ω).toReal / P.γ)

/-- **Test functions on `Ω̄ × [0, T)`.** A function `φ : ℝⁿ → ℝ → ℝ` is a test function for the
time horizon `T` when `(x, t) ↦ φ x t` is `C^∞` on `ℝⁿ × ℝ` and there is `T' < T` with
`φ x t = 0` for every `x` and every `t ≥ T'`. This class replaces the source's
`C₀^∞(Ω̄ × [0, T))`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, Definition 3.1. -/
def IsTestFunction (T : ℝ) (φ : E n → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun z : E n × ℝ => φ z.1 z.2) ∧ ∃ T' < T, ∀ x t, T' ≤ t → φ x t = 0

/-- **Membership in `L²((0, T); W^{1,2}(Ω))` with a given weak gradient.** A function
`u : ℝⁿ → ℝ → ℝ` and a gradient `G : Fin n → ℝⁿ → ℝ → ℝ` satisfy this when `(x, t) ↦ u x t` and
every `(x, t) ↦ G i x t` lie in `L²(Ω × (0, T))`, and for almost every `t ∈ (0, T)` the slices
`u · t` and `G i · t` lie in `L²(Ω)` and `G i · t` is the weak partial derivative `∂ᵢ(u · t)` on
`Ω` (`IsWeakPartialDerivOn`).

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the spaces `L²((0,T); W^{1,2}(Ω))` in
Definition 3.1. -/
def MemL2H1 (Ω : Set (E n)) (T : ℝ) (u : E n → ℝ → ℝ) (G : Fin n → E n → ℝ → ℝ) : Prop :=
  MemLp (fun z : E n × ℝ => u z.1 z.2) 2 (volume.restrict (Ω ×ˢ Ioo 0 T)) ∧
  (∀ i, MemLp (fun z : E n × ℝ => G i z.1 z.2) 2 (volume.restrict (Ω ×ˢ Ioo 0 T))) ∧
  ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (fun x => u x t) 2 (volume.restrict Ω) ∧
    ∀ i, MemLp (fun x => G i x t) 2 (volume.restrict Ω) ∧
      IsWeakPartialDerivOn Ω i (fun x => u x t) (fun x => G i x t)

/-- **Weak solution on `Ω × (0, T)` (Definition 3.1).** For parameters `P`, a diffusivity `D`
and initial data `m₀`, `p₀`, `v₀` integrable on `Ω`, functions `m`, `p`, `v : ℝⁿ → ℝ → ℝ` form
a weak solution on `Q = Ω × (0, T)` when they are almost everywhere nonnegative on `Q`;
`m ∈ L¹((0, T); L²(Ω))` (jointly measurable on `Q`, with `L²(Ω)` slices for almost every `t`
whose norms are integrable over `(0, T)`); `p, v ∈ L^∞(Q)`; `D(m, p, v) ∈ L^∞(Q)`; and there
are weak gradients `Gm` of `√(1 + m)`, `Gp` of `p` and `Gv` of `v` in the sense of `MemL2H1`,
with `√m Gpᵢ, √m Gvᵢ ∈ L²(Q)`, such that every test function `φ` (`IsTestFunction`) satisfies

* `-∫_Q m ∂ₜφ - ∫_Ω m₀ φ(·, 0) = -2∫_Q D(m,p,v) √(1+m) Gm·∇φ + ∫_Q c₁ v/(1+v) m Gv·∇φ` -
  `∫_Q c₂ m Gp·∇φ + ∫_Q (λp - γm) φ`,
* `-∫_Q p ∂ₜφ - ∫_Ω p₀ φ(·, 0) = ∫_Q (μp(1 - (m+p) - η₁v) - λp + γm) φ`,
* `-∫_Q v ∂ₜφ - ∫_Ω v₀ φ(·, 0) = ∫_Q (-αmv - βpv + μ_v v(1-v)) φ`,

where `∂ₜφ` and `∇φ` are classical derivatives and `G·∇φ = ∑ᵢ Gᵢ ∂ᵢφ`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, Definition 3.1 with (3.6)–(3.8). -/
def IsWeakSolution (Ω : Set (E n)) (P : Parameters) (D : ℝ → ℝ → ℝ → ℝ)
    (m₀ p₀ v₀ : E n → ℝ) (T : ℝ) (m p v : E n → ℝ → ℝ) : Prop :=
  IntegrableOn m₀ Ω ∧ IntegrableOn p₀ Ω ∧ IntegrableOn v₀ Ω ∧
  (∀ᵐ z ∂(volume.restrict (Ω ×ˢ Ioo 0 T)), 0 ≤ m z.1 z.2 ∧ 0 ≤ p z.1 z.2 ∧ 0 ≤ v z.1 z.2) ∧
  AEStronglyMeasurable (fun z : E n × ℝ => m z.1 z.2) (volume.restrict (Ω ×ˢ Ioo 0 T)) ∧
  (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (fun x => m x t) 2 (volume.restrict Ω)) ∧
  IntegrableOn (fun t => (eLpNorm (fun x => m x t) 2 (volume.restrict Ω)).toReal) (Ioo 0 T) ∧
  MemLp (fun z : E n × ℝ => p z.1 z.2) ⊤ (volume.restrict (Ω ×ˢ Ioo 0 T)) ∧
  MemLp (fun z : E n × ℝ => v z.1 z.2) ⊤ (volume.restrict (Ω ×ˢ Ioo 0 T)) ∧
  MemLp (fun z : E n × ℝ => D (m z.1 z.2) (p z.1 z.2) (v z.1 z.2)) ⊤
    (volume.restrict (Ω ×ˢ Ioo 0 T)) ∧
  ∃ Gm Gp Gv : Fin n → E n → ℝ → ℝ,
    MemL2H1 Ω T (fun x t => √(1 + m x t)) Gm ∧ MemL2H1 Ω T p Gp ∧ MemL2H1 Ω T v Gv ∧
    (∀ i, MemLp (fun z : E n × ℝ => √(m z.1 z.2) * Gp i z.1 z.2) 2
      (volume.restrict (Ω ×ˢ Ioo 0 T))) ∧
    (∀ i, MemLp (fun z : E n × ℝ => √(m z.1 z.2) * Gv i z.1 z.2) 2
      (volume.restrict (Ω ×ˢ Ioo 0 T))) ∧
    ∀ φ : E n → ℝ → ℝ, IsTestFunction T φ →
      (-(∫ z in Ω ×ˢ Ioo 0 T, m z.1 z.2 * deriv (φ z.1) z.2) - (∫ x in Ω, m₀ x * φ x 0) =
        -2 * (∫ z in Ω ×ˢ Ioo 0 T, D (m z.1 z.2) (p z.1 z.2) (v z.1 z.2) * √(1 + m z.1 z.2) *
            ∑ i, Gm i z.1 z.2 * partialDeriv i (fun y => φ y z.2) z.1) +
          (∫ z in Ω ×ˢ Ioo 0 T, P.c₁ * v z.1 z.2 / (1 + v z.1 z.2) * m z.1 z.2 *
            ∑ i, Gv i z.1 z.2 * partialDeriv i (fun y => φ y z.2) z.1) -
          (∫ z in Ω ×ˢ Ioo 0 T, P.c₂ * m z.1 z.2 *
            ∑ i, Gp i z.1 z.2 * partialDeriv i (fun y => φ y z.2) z.1) +
          (∫ z in Ω ×ˢ Ioo 0 T, (P.lam * p z.1 z.2 - P.γ * m z.1 z.2) * φ z.1 z.2)) ∧
      (-(∫ z in Ω ×ˢ Ioo 0 T, p z.1 z.2 * deriv (φ z.1) z.2) - (∫ x in Ω, p₀ x * φ x 0) =
        (∫ z in Ω ×ˢ Ioo 0 T, (P.μ * p z.1 z.2 * (1 - (m z.1 z.2 + p z.1 z.2) -
            P.η₁ * v z.1 z.2) - P.lam * p z.1 z.2 + P.γ * m z.1 z.2) * φ z.1 z.2)) ∧
      (-(∫ z in Ω ×ˢ Ioo 0 T, v z.1 z.2 * deriv (φ z.1) z.2) - (∫ x in Ω, v₀ x * φ x 0) =
        (∫ z in Ω ×ˢ Ioo 0 T, (-P.α * m z.1 z.2 * v z.1 z.2 - P.β * p z.1 z.2 * v z.1 z.2 +
            P.μv * v z.1 z.2 * (1 - v z.1 z.2)) * φ z.1 z.2))

/-- **Global weak solution.** Functions `m`, `p`, `v` form a global weak solution when they form
a weak solution (`IsWeakSolution`) on `Ω × (0, T)` for every `T > 0`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the last sentence of Definition 3.1. -/
def IsGlobalWeakSolution (Ω : Set (E n)) (P : Parameters) (D : ℝ → ℝ → ℝ → ℝ)
    (m₀ p₀ v₀ : E n → ℝ) (m p v : E n → ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → IsWeakSolution Ω P D m₀ p₀ v₀ T m p v

/-- **The class `C^{2,1}(Ω̄ × [0, ∞))`.** A function `u : ℝⁿ → ℝ → ℝ` is in this class when
`(x, t) ↦ u x t` is continuous on `closure Ω × [0, ∞)`; for every `t ≥ 0` the slice `u · t` is
`C²` on `closure Ω`, and its first derivative and second iterated derivative within `closure Ω`
are continuous in `(x, t)` on `closure Ω × [0, ∞)`; and for every `x ∈ closure Ω` the map
`u x` is differentiable on `[0, ∞)`, with derivative within `[0, ∞)` continuous in `(x, t)` on
`closure Ω × [0, ∞)`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, Lemma 3.3. -/
def IsC21 (Ω : Set (E n)) (u : E n → ℝ → ℝ) : Prop :=
  ContinuousOn (fun z : E n × ℝ => u z.1 z.2) (closure Ω ×ˢ Ici 0) ∧
  (∀ t : ℝ, 0 ≤ t → ContDiffOn ℝ 2 (fun x => u x t) (closure Ω)) ∧
  ContinuousOn (fun z : E n × ℝ => fderivWithin ℝ (fun x => u x z.2) (closure Ω) z.1)
    (closure Ω ×ˢ Ici 0) ∧
  ContinuousOn (fun z : E n × ℝ => iteratedFDerivWithin ℝ 2 (fun x => u x z.2) (closure Ω) z.1)
    (closure Ω ×ˢ Ici 0) ∧
  (∀ x ∈ closure Ω, DifferentiableOn ℝ (u x) (Ici 0)) ∧
  ContinuousOn (fun z : E n × ℝ => derivWithin (u z.1) (Ici 0) z.2) (closure Ω ×ˢ Ici 0)

/-- **Classical solution of the regularized problem (3.9).** For parameters `P`, a diffusivity
`D`, an exponent `θ`, a regularization `ε` and initial data `m₀`, `p₀`, `v₀`, functions `m`, `p`,
`v` in `C^{2,1}(Ω̄ × [0, ∞))` (`IsC21`) solve the regularized problem when, for `x ∈ Ω` and
`t > 0`,

* `∂ₜm = ∇·(D(m,p,v)∇m - c₁ v/(1+v) m∇v + c₂ m∇p) + λp - γm - ε m^θ`,
* `∂ₜp = εΔp + μp(1 - (m+p) - η₁v) - λp + γm`,
* `∂ₜv = εΔv - αmv - βpv + μ_v v(1-v)`,

with classical derivatives (the divergence is `∑ᵢ ∂ᵢ` of the flux components and
`Δ = ∑ᵢ ∂ᵢ∂ᵢ`) and `m^θ` the real power; when the normal derivatives (`normalDeriv`) of
`m(·, t)`, `p(·, t)`, `v(·, t)` vanish at every frontier point of `Ω` for `t > 0`; and when
`m(·, 0) = m₀`, `p(·, 0) = p₀`, `v(·, 0) = v₀` on `closure Ω`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, (3.9) and Lemma 3.3. -/
def IsClassicalSolutionReg (Ω : Set (E n)) (ρ : E n → ℝ) (P : Parameters)
    (D : ℝ → ℝ → ℝ → ℝ) (θ ε : ℝ) (m₀ p₀ v₀ : E n → ℝ) (m p v : E n → ℝ → ℝ) : Prop :=
  IsC21 Ω m ∧ IsC21 Ω p ∧ IsC21 Ω v ∧
  (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    deriv (m x) t =
        (∑ i, partialDeriv i (fun y => D (m y t) (p y t) (v y t) *
            partialDeriv i (fun y' => m y' t) y -
          P.c₁ * v y t / (1 + v y t) * m y t * partialDeriv i (fun y' => v y' t) y +
          P.c₂ * m y t * partialDeriv i (fun y' => p y' t) y) x) +
        P.lam * p x t - P.γ * m x t - ε * m x t ^ θ ∧
    deriv (p x) t = ε * (∑ i, partialDeriv i (partialDeriv i (fun y => p y t)) x) +
        P.μ * p x t * (1 - (m x t + p x t) - P.η₁ * v x t) - P.lam * p x t + P.γ * m x t ∧
    deriv (v x) t = ε * (∑ i, partialDeriv i (partialDeriv i (fun y => v y t)) x) -
        P.α * m x t * v x t - P.β * p x t * v x t + P.μv * v x t * (1 - v x t)) ∧
  (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → normalDeriv Ω ρ (fun y => m y t) x = 0 ∧
    normalDeriv Ω ρ (fun y => p y t) x = 0 ∧ normalDeriv Ω ρ (fun y => v y t) x = 0) ∧
  ∀ x ∈ closure Ω, m x 0 = m₀ x ∧ p x 0 = p₀ x ∧ v x 0 = v₀ x

/-- **Initial data are integrable.** If `Ω ⊆ ℝⁿ` is bounded and `m₀`, `p₀`, `v₀` are initial
data on `Ω` (`InitialData`), then `m₀`, `p₀` and `v₀` are integrable on `Ω`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, hypothesis (3.4) and the integrals of the
initial data in Definition 3.1. -/
theorem InitialData.integrableOn {Ω : Set (E n)} {m₀ p₀ v₀ : E n → ℝ}
    (hb : Bornology.IsBounded Ω) (h : InitialData Ω m₀ p₀ v₀) :
    IntegrableOn m₀ Ω ∧ IntegrableOn p₀ Ω ∧ IntegrableOn v₀ Ω := by
  have hc : IsCompact (closure Ω) := hb.isCompact_closure
  exact ⟨(h.1.integrableOn_compact hc).mono_set subset_closure,
    (h.2.1.integrableOn_compact hc).mono_set subset_closure,
    (h.2.2.1.integrableOn_compact hc).mono_set subset_closure⟩

/-- **The bound `A` is positive.** For parameters `P`, a set `Ω` and an approximating family
`p₀ε`, `pBound P Ω p₀ε > 0`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the definition of `A` in (3.13). -/
theorem pBound_pos (P : Parameters) (Ω : Set (E n)) (p₀ε : ℝ → E n → ℝ) :
    0 < pBound P Ω p₀ε :=
  lt_of_lt_of_le (div_pos P.γ_pos P.μ_pos) (le_max_right _ _)

/-- **The bound `A` dominates the approximating data.** If the values `p₀ε ε x` for
`ε ∈ (0, 1)` and `x ∈ Ω` form a set bounded above, then `p₀ε ε x ≤ pBound P Ω p₀ε` for every
`ε ∈ (0, 1)` and `x ∈ Ω`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the definition of `A` in (3.13). -/
theorem le_pBound (P : Parameters) {Ω : Set (E n)} {p₀ε : ℝ → E n → ℝ}
    (hb : BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ω, p₀ε ε x = y}) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) {x : E n} (hx : x ∈ Ω) : p₀ε ε x ≤ pBound P Ω p₀ε :=
  le_trans (le_csSup hb ⟨ε, hε, x, hx, rfl⟩) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- **The bound `L` is at least one.** For a set `Ω` and an approximating family `v₀ε`,
`vBound Ω v₀ε ≥ 1`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the definition of `L` in (3.14). -/
theorem one_le_vBound (Ω : Set (E n)) (v₀ε : ℝ → E n → ℝ) : 1 ≤ vBound Ω v₀ε :=
  le_max_right _ _

/-- **The bound `L` dominates the approximating data.** If the values `v₀ε ε x` for
`ε ∈ (0, 1)` and `x ∈ Ω` form a set bounded above, then `v₀ε ε x ≤ vBound Ω v₀ε` for every
`ε ∈ (0, 1)` and `x ∈ Ω`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, the definition of `L` in (3.14). -/
theorem le_vBound {Ω : Set (E n)} {v₀ε : ℝ → E n → ℝ}
    (hb : BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ω, v₀ε ε x = y}) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) {x : E n} (hx : x ∈ Ω) : v₀ε ε x ≤ vBound Ω v₀ε :=
  le_trans (le_csSup hb ⟨ε, hε, x, hx, rfl⟩) (le_max_left _ _)

/-- **The proliferation reaction is nonpositive at `A`.** For parameters `P`, a set `Ω`, an
approximating family `p₀ε` and reals `m ≥ 0` and `v ≥ 0`, the reaction term of the `p`-equation
evaluated at `p = A = pBound P Ω p₀ε` is nonpositive:
`μA(1 - (m + A) - η₁v) - λA + γm ≤ 0`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, proof of Lemma 3.4 (the comparison argument
for (3.13)). -/
theorem pReaction_nonpos_at_pBound (P : Parameters) (Ω : Set (E n)) (p₀ε : ℝ → E n → ℝ)
    {m v : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) :
    P.μ * pBound P Ω p₀ε * (1 - (m + pBound P Ω p₀ε) - P.η₁ * v) -
      P.lam * pBound P Ω p₀ε + P.γ * m ≤ 0 := by
  set A := pBound P Ω p₀ε with hA
  have hμ := P.μ_pos
  have h1 : P.γ / P.μ ≤ A := le_max_right _ _
  have h2 : 1 - P.lam / P.μ ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA0 : 0 < A := pBound_pos P Ω p₀ε
  have h1' : P.γ ≤ P.μ * A := by
    have := mul_le_mul_of_nonneg_left h1 hμ.le
    rwa [mul_div_cancel₀ _ hμ.ne'] at this
  have h2' : P.μ - P.lam ≤ P.μ * A := by
    have := mul_le_mul_of_nonneg_left h2 hμ.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hμ.ne'] at this
  have e : P.μ * A * (1 - (m + A) - P.η₁ * v) - P.lam * A + P.γ * m =
      A * (P.μ - P.lam - P.μ * A) + m * (P.γ - P.μ * A) - P.μ * A * P.η₁ * v := by ring
  rw [e]
  have t1 : A * (P.μ - P.lam - P.μ * A) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hA0.le (by linarith)
  have t2 : m * (P.γ - P.μ * A) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm (by linarith)
  have t3 : 0 ≤ P.μ * A * P.η₁ * v :=
    mul_nonneg (mul_nonneg (mul_nonneg hμ.le hA0.le) P.η₁_pos.le) hv
  linarith

/-- **The tissue reaction is nonpositive at `L`.** For parameters `P`, a set `Ω`, an
approximating family `v₀ε` and reals `m ≥ 0` and `p ≥ 0`, the reaction term of the
`v`-equation evaluated at `v = L = vBound Ω v₀ε` is nonpositive:
`-αmL - βpL + μ_v L(1 - L) ≤ 0`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, proof of Lemma 3.4 (the comparison argument
for (3.14)). -/
theorem vReaction_nonpos_at_vBound (P : Parameters) (Ω : Set (E n)) (v₀ε : ℝ → E n → ℝ)
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) :
    -P.α * m * vBound Ω v₀ε - P.β * p * vBound Ω v₀ε +
      P.μv * vBound Ω v₀ε * (1 - vBound Ω v₀ε) ≤ 0 := by
  set L := vBound Ω v₀ε with hL
  have hL1 : 1 ≤ L := one_le_vBound Ω v₀ε
  have t1 : 0 ≤ P.α * m * L := mul_nonneg (mul_nonneg P.α_pos.le hm) (by linarith)
  have t2 : 0 ≤ P.β * p * L := mul_nonneg (mul_nonneg P.β_pos.le hp) (by linarith)
  have t3 : P.μv * L * (1 - L) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.μv_pos.le (by linarith)) (by linarith)
  have e : -P.α * m * L = -(P.α * m * L) := by ring
  linarith

private theorem le_max_of_hasDerivAt_le {y y' : ℝ → ℝ} {a g : ℝ} (hg : 0 < g)
    (hc : ContinuousOn y (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt y (y' t) t)
    (hle : ∀ t, 0 < t → y' t ≤ a - g * y t) {t : ℝ} (ht : 0 ≤ t) :
    y t ≤ max (y 0) (a / g) := by
  set z : ℝ → ℝ := fun s => Real.exp (g * s) * (y s - a / g) with hz
  have hzc : ContinuousOn z (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hc.sub continuousOn_const)
  have hzd : ∀ s, 0 < s → HasDerivAt z (Real.exp (g * s) * (y' s + g * y s - a)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => Real.exp (g * s)) (Real.exp (g * s) * g) s := by
      have := ((hasDerivAt_id s).const_mul g).exp
      simpa using this
    have h2 : HasDerivAt (fun s => y s - a / g) (y' s) s := (hd s hs).sub_const _
    convert h1.mul h2 using 1
    field_simp
    ring
  have hanti : AntitoneOn z (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hzc
    · intro s hs
      rw [interior_Ici] at hs
      exact (hzd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hzd s hs).deriv]
      have h := hle s hs
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hz0 : z t ≤ z 0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [hz, mul_zero, Real.exp_zero, one_mul] at hz0
  have he : 1 ≤ Real.exp (g * t) := Real.one_le_exp (by positivity)
  rcases le_or_gt (y t - a / g) 0 with h | h
  · exact le_trans (by linarith) (le_max_right _ _)
  · have : y t - a / g ≤ y 0 - a / g := by nlinarith
    exact le_trans (by linarith) (le_max_left _ _)

/-- **The mass bound `B` from the switching balance.** Let `P` be parameters, `Ω ⊆ ℝⁿ`, and
`m₀ε`, `p₀ε` approximating families such that the masses `∫_Ω m₀ε ε`, `ε ∈ (0, 1)`, form a set
bounded above. Fix `ε ∈ (0, 1)` and a function `M` with `M 0 = ∫_Ω m₀ε ε`, continuous on
`[0, ∞)`, with derivative `M' t` at every `t > 0` satisfying
`M' t ≤ λ A |Ω| - γ M t` (`A = pBound P Ω p₀ε`, `|Ω| = (volume Ω).toReal`). Then
`M t ≤ massBound P Ω p₀ε m₀ε` for every `t ≥ 0`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, proof of Lemma 3.4 (the differential
inequality for `∫_Ω m_ε` and the deduction of (3.15)). -/
theorem mass_le_massBound (P : Parameters) {Ω : Set (E n)} {p₀ε m₀ε : ℝ → E n → ℝ}
    (hmb : BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∫ x in Ω, m₀ε ε x = y}) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) {M M' : ℝ → ℝ} (hM0 : M 0 = ∫ x in Ω, m₀ε ε x)
    (hc : ContinuousOn M (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt M (M' t) t)
    (hle : ∀ t, 0 < t → M' t ≤ P.lam * pBound P Ω p₀ε * (volume Ω).toReal - P.γ * M t)
    {t : ℝ} (ht : 0 ≤ t) : M t ≤ massBound P Ω p₀ε m₀ε := by
  have h := le_max_of_hasDerivAt_le P.γ_pos hc hd hle ht
  have h0 : M 0 ≤ initialMassSup Ω m₀ε := by
    rw [hM0]
    exact le_csSup hmb ⟨ε, hε, rfl⟩
  unfold massBound
  exact le_trans h (max_le_max h0 le_rfl)

/-- **The mass of a regularized solution tends to its initial mass.** Let `Ω ⊆ ℝⁿ` be a bounded
smooth domain with defining function `ρ` (`IsSmoothBoundedDomain`), and let `m`, `p`, `v` be a
classical solution of the regularized problem with parameters `P`, diffusivity `D`, exponent `θ`,
regularization `ε` and initial data `m₀`, `p₀`, `v₀` (`IsClassicalSolutionReg`). Then
`∫_Ω m(·, t) → ∫_Ω m₀` as `t → 0⁺`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3: the regularized solutions of Lemma 3.3, which
are continuous on `Ω̄ × [0, T_ε)`, and their masses in (3.15). -/
theorem tendsto_mass_nhdsGT_zero {Ω : Set (E n)} {ρ : E n → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω ρ) {P : Parameters} {D : ℝ → ℝ → ℝ → ℝ} {θ ε : ℝ}
    {m₀ p₀ v₀ : E n → ℝ} {m p v : E n → ℝ → ℝ}
    (hsol : IsClassicalSolutionReg Ω ρ P D θ ε m₀ p₀ v₀ m p v) :
    Tendsto (fun t => ∫ x in Ω, m x t) (𝓝[>] 0) (𝓝 (∫ x in Ω, m₀ x)) := by
  have hopen : IsOpen Ω := by
    rw [hΩ.2.1]
    exact isOpen_lt hΩ.1.continuous continuous_const
  have hb : Bornology.IsBounded Ω := hΩ.2.2.2.1
  have hcont : ContinuousOn (fun z : E n × ℝ => m z.1 z.2) (closure Ω ×ˢ Ici 0) := hsol.1.1
  have hinit : ∀ x ∈ closure Ω, m x 0 = m₀ x := fun x hx => (hsol.2.2.2.2.2 x hx).1
  have hKc : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hb.isCompact_closure.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hKc.exists_bound_of_continuousOn
    (hcont.mono (prod_mono subset_rfl Icc_subset_Ici_self))
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hint : (∫ x in Ω, m₀ x) = ∫ x in Ω, m x 0 :=
    setIntegral_congr_fun hopen.measurableSet fun x hx => (hinit x (subset_closure hx)).symm
  rw [hint]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hc' : ContinuousOn (fun x => m x t) (closure Ω) :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hx, mem_Ici.2 (le_of_lt ht)⟩)
    exact (hc'.aestronglyMeasurable isClosed_closure.measurableSet).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    refine ae_restrict_of_forall_mem hopen.measurableSet fun x hx => ?_
    exact hK (x, t) ⟨subset_closure hx, ht.1.le, ht.2.le⟩
  · exact integrable_const K
  · refine ae_restrict_of_forall_mem hopen.measurableSet fun x hx => ?_
    have h1 : ContinuousWithinAt (fun z : E n × ℝ => m z.1 z.2) (closure Ω ×ˢ Ici 0) (x, 0) :=
      hcont _ ⟨subset_closure hx, le_rfl⟩
    have h2 : Tendsto (fun t : ℝ => (x, t)) (𝓝[>] 0) (𝓝[closure Ω ×ˢ Ici 0] (x, 0)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact ((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ⟨subset_closure hx, le_of_lt ht⟩
    exact h1.tendsto.comp h2

/-- **A larger initial mass breaks the bound with `∫ m₀` for small times.** Let `Ω ⊆ ℝⁿ` be a
bounded smooth domain with defining function `ρ`, `P` parameters, `m₀` a function, `m₀ε`,
`p₀ε`, `v₀ε` approximating families, and fix `ε`. Let `m`, `p`, `v` be a classical solution of
the regularized problem with diffusivity `D`, exponent `θ`, regularization `ε` and initial data
`m₀ε ε`, `p₀ε ε`, `v₀ε ε` (`IsClassicalSolutionReg`). If
`∫_Ω m₀ε ε > max {∫_Ω m₀, λA|Ω|/γ}` (`A = pBound P Ω p₀ε`, `|Ω| = (volume Ω).toReal`), then
`∫_Ω m(·, t) > max {∫_Ω m₀, λA|Ω|/γ}` for all sufficiently small `t > 0`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3: the regularized solutions of Lemma 3.3 and
the level in the bound (3.15). -/
theorem mass_gt_near_zero {Ω : Set (E n)} {ρ : E n → ℝ} (hΩ : IsSmoothBoundedDomain Ω ρ)
    {P : Parameters} {D : ℝ → ℝ → ℝ → ℝ} {θ ε : ℝ} {m₀ : E n → ℝ}
    {m₀ε p₀ε v₀ε : ℝ → E n → ℝ} {m p v : E n → ℝ → ℝ}
    (hsol : IsClassicalSolutionReg Ω ρ P D θ ε (m₀ε ε) (p₀ε ε) (v₀ε ε) m p v)
    (hgt : max (∫ x in Ω, m₀ x) (P.lam * pBound P Ω p₀ε * (volume Ω).toReal / P.γ) <
      ∫ x in Ω, m₀ε ε x) :
    ∀ᶠ t in 𝓝[>] 0,
      max (∫ x in Ω, m₀ x) (P.lam * pBound P Ω p₀ε * (volume Ω).toReal / P.γ) <
        ∫ x in Ω, m x t :=
  (tendsto_mass_nhdsGT_zero hΩ hsol).eventually (lt_mem_nhds hgt)

/-- **A smaller initial mass keeps the bound with `∫ m₀` for small times.** Let `Ω ⊆ ℝⁿ` be a
bounded smooth domain with defining function `ρ`, `P` parameters, `m₀` a function, `m₀ε`,
`p₀ε`, `v₀ε` approximating families, and fix `ε`. Let `m`, `p`, `v` be a classical solution of
the regularized problem with diffusivity `D`, exponent `θ`, regularization `ε` and initial data
`m₀ε ε`, `p₀ε ε`, `v₀ε ε` (`IsClassicalSolutionReg`). If `∫_Ω m₀ε ε < λA|Ω|/γ`
(`A = pBound P Ω p₀ε`, `|Ω| = (volume Ω).toReal`), then
`∫_Ω m(·, t) ≤ max {∫_Ω m₀, λA|Ω|/γ}` for all sufficiently small `t > 0`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3: the regularized solutions of Lemma 3.3 and
the level in the bound (3.15). -/
theorem mass_le_near_zero {Ω : Set (E n)} {ρ : E n → ℝ} (hΩ : IsSmoothBoundedDomain Ω ρ)
    {P : Parameters} {D : ℝ → ℝ → ℝ → ℝ} {θ ε : ℝ} {m₀ : E n → ℝ}
    {m₀ε p₀ε v₀ε : ℝ → E n → ℝ} {m p v : E n → ℝ → ℝ}
    (hsol : IsClassicalSolutionReg Ω ρ P D θ ε (m₀ε ε) (p₀ε ε) (v₀ε ε) m p v)
    (hlt : ∫ x in Ω, m₀ε ε x < P.lam * pBound P Ω p₀ε * (volume Ω).toReal / P.γ) :
    ∀ᶠ t in 𝓝[>] 0, (∫ x in Ω, m x t) ≤
      max (∫ x in Ω, m₀ x) (P.lam * pBound P Ω p₀ε * (volume Ω).toReal / P.γ) := by
  filter_upwards [(tendsto_mass_nhdsGT_zero hΩ hsol).eventually (gt_mem_nhds hlt)] with t ht
  exact le_trans ht.le (le_max_right _ _)

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
