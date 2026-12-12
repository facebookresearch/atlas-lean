/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.FisherKPPRadiotherapy
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.PDE.NeumannCylinder

/-!
# Well-posedness of a chemotactic reaction–diffusion SIR model

Colli, Marinoschi, Rocca and Viguerie's chemotactic SIR model on a bounded smooth domain has
susceptible, infected and removed densities `(s, i, r)`. Its infected flux contains the
Keller–Segel term `χ(x, t, i) ∇s`, and its standard incidence is `β s i / (s + i + r)`, interpreted
as zero where all three densities vanish.

This file states existence, positivity, additional susceptible regularity, uniqueness and the
vanishing-diffusion limit. Weak solutions use the source's space
`H¹(0,T;(H¹(Ω))') ∩ C([0,T];L²(Ω)) ∩ L²(0,T;H¹(Ω))`; the variational identities use tests that may
meet the spatial boundary, so they encode the no-flux conditions.

Source: P. Colli, G. Marinoschi, E. Rocca and A. Viguerie, "Chemotaxis-inspired PDE model for
airborne infectious disease transmission: analysis and simulations", *Journal of Nonlinear
Science* 35 (2025), 28, <https://doi.org/10.1007/s00332-024-10121-8>; arXiv:2404.17506v2 (2025),
Theorems 3.1–3.2, Propositions 3.3–3.4, Theorem 3.5 and Theorem 4.1.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ChemotacticSIRWellPosednessWanted

open Filter Function MeasureTheory Set Topology
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy (IsSpatialWeakGradient)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (MemCSobolev MemH1TimeSobolev MemLqSobolev MemSobolevOn IsTimeTestFunction dualTimeDerivNorm
    cylinder timeDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain MemNeumannH2)

/-- Data of the chemotactic reaction–diffusion SIR model, apart from its three diffusion
coefficients. Space-time functions are curried with time first.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Section 2,
equations (2.11)–(2.24). -/
structure Model (d : ℕ) where
  /-- The spatial domain. -/
  Ω : Set (E d)
  /-- The final time. -/
  T : ℝ
  /-- The contact rate. -/
  beta : ℝ → E d → ℝ
  /-- The removal rate; `Model.Assumptions` requires it to be positive. -/
  removal : ℝ
  /-- The chemotactic sensitivity `χ(x, t, v)`. -/
  chi : ℝ → E d → ℝ → ℝ
  /-- Initial susceptible density. -/
  s0 : E d → ℝ
  /-- Initial infected density. -/
  i0 : E d → ℝ
  /-- Initial removed density. -/
  r0 : E d → ℝ

/-- The space-time cylinder `Q = (0, T) × Ω`, open when `Ω` is, as `Model.Assumptions` requires.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Section 2. -/
def Model.Q {d : ℕ} (M : Model d) : Set (ℝ × E d) :=
  cylinder M.T M.Ω

/-- One diffusion coefficient for each of the susceptible, infected and removed compartments.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), assumption (3.1). -/
abbrev Diffusivities (d : ℕ) := Fin 3 → ℝ → E d → ℝ

/-- Replace the susceptible and removed diffusivities by spatially and temporally constant values,
leaving the infected diffusivity unchanged.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Theorem 4.1. -/
def withOuterDiffusivities {d : ℕ} (nu : Diffusivities d) (nus nur : ℝ) : Diffusivities d :=
  fun j => if j = 0 then fun _ _ => nus else if j = 1 then nu 1 else fun _ _ => nur

/-- The source's assumptions (3.2)–(3.6), apart from the ellipticity bounds on the diffusion
coefficients: bounded nonnegative contact rate, positive removal rate, bounded Carathéodory
chemotactic sensitivity with `|χ(x,t,v)| ≤ χM` and `|χ(x,t,v)| ≤ χ1M v` for `v ≥ 0`, and
nonnegative `L²` initial data with a bounded susceptible component.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025),
assumptions (3.2)–(3.6). -/
structure Model.Assumptions {d : ℕ} (M : Model d) (betaM chiM chi1M sM : ℝ) : Prop where
  /-- The domain is bounded and smooth. -/
  domain : IsSmoothBoundedDomain M.Ω
  /-- The final time is positive. -/
  T_pos : 0 < M.T
  /-- The coefficient bounds and susceptible upper bound are nonnegative, with `sM > 0`. -/
  constants : 0 ≤ betaM ∧ 0 ≤ chiM ∧ 0 ≤ chi1M ∧ 0 < sM
  /-- `β ∈ L∞(Q)`. -/
  beta_memLp : MemLp (uncurry M.beta) ∞ (volume.restrict M.Q)
  /-- `0 ≤ β ≤ βM` almost everywhere in `Q`. -/
  beta_bounds : ∀ᵐ p ∂(volume.restrict M.Q), 0 ≤ M.beta p.1 p.2 ∧ M.beta p.1 p.2 ≤ betaM
  /-- The removal rate is positive. -/
  removal_pos : 0 < M.removal
  /-- `χ` is Carathéodory: measurable in `(t,x)` at each value and continuous in the value almost
everywhere. -/
  chi_caratheodory :
    (∀ v, AEStronglyMeasurable (fun p : ℝ × E d => M.chi p.1 p.2 v) (volume.restrict M.Q)) ∧
      ∀ᵐ p ∂(volume.restrict M.Q), Continuous (M.chi p.1 p.2)
  /-- The two bounds on `χ` hold almost everywhere in `Q` for every nonnegative value. -/
  chi_bounds : ∀ᵐ p ∂(volume.restrict M.Q), ∀ v : ℝ, 0 ≤ v →
    |M.chi p.1 p.2 v| ≤ chiM ∧ |M.chi p.1 p.2 v| ≤ chi1M * v
  /-- The three initial densities belong to `L²(Ω)`. -/
  initial_memLp : MemLp M.s0 2 (volume.restrict M.Ω) ∧
    MemLp M.i0 2 (volume.restrict M.Ω) ∧ MemLp M.r0 2 (volume.restrict M.Ω)
  /-- The initial densities are nonnegative and `s0 ≤ sM` almost everywhere. -/
  initial_bounds : ∀ᵐ x ∂(volume.restrict M.Ω),
    0 ≤ M.s0 x ∧ M.s0 x ≤ sM ∧ 0 ≤ M.i0 x ∧ 0 ≤ M.r0 x

/-- Uniform ellipticity assumption (3.1) for the three diffusion coefficients:
`0 < νm ≤ νs, νi, νr ≤ νM` almost everywhere in `Q`, with every coefficient in `L∞(Q)`.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), assumption (3.1). -/
structure DiffusionAssumptions {d : ℕ} (M : Model d) (nu : Diffusivities d)
    (nuM nuMax : ℝ) : Prop where
  /-- The common lower ellipticity bound is positive. -/
  lower_pos : 0 < nuM
  /-- The diffusion coefficients belong to `L∞(Q)`. -/
  memLp : ∀ c, MemLp (uncurry (nu c)) ∞ (volume.restrict M.Q)
  /-- The common lower and upper bounds. -/
  bounds : ∀ c, ∀ᵐ p ∂(volume.restrict M.Q),
    nuM ≤ nu c p.1 p.2 ∧ nu c p.1 p.2 ≤ nuMax

/-- A candidate state together with candidate spatial gradients of its three components.
`IsSpatialWeakGradient` requires them to be weak gradients.

Source: introduced here to package the unknowns and gradients in the variational formulation of
Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Theorem 3.1. -/
structure State (d : ℕ) where
  /-- Susceptible density. -/
  s : ℝ → E d → ℝ
  /-- Infected density. -/
  i : ℝ → E d → ℝ
  /-- Removed density. -/
  r : ℝ → E d → ℝ
  /-- Candidate weak spatial gradient of `s`. -/
  Ds : Fin d → ℝ → E d → ℝ
  /-- Candidate weak spatial gradient of `i`. -/
  Di : Fin d → ℝ → E d → ℝ
  /-- Candidate weak spatial gradient of `r`. -/
  Dr : Fin d → ℝ → E d → ℝ

/-- The source's weak-solution regularity
`H¹(0,T;(H¹(Ω))') ∩ C([0,T];L²(Ω)) ∩ L²(0,T;H¹(Ω))`, with a chosen weak spatial gradient.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Theorem 3.1, (3.15). -/
def HasWeakRegularity {d : ℕ} (M : Model d) (u : ℝ → E d → ℝ)
    (Du : Fin d → ℝ → E d → ℝ) : Prop :=
  IsSpatialWeakGradient M.Ω M.T u Du ∧ MemCSobolev 0 M.T M.Ω u ∧
    dualTimeDerivNorm M.T M.Ω u ≠ ∞

/-- Standard incidence `β s i / (s + i + r + ε)`. For `ε = 0`, Lean's division convention makes
it zero where all three nonnegative densities vanish.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), equations (2.20)–(2.21),
(3.12)–(3.14), and Theorem 3.2, (3.49). -/
noncomputable def incidence {d : ℕ} (M : Model d) (epsilon : ℝ) (X : State d)
    (t : ℝ) (x : E d) : ℝ :=
  M.beta t x * X.s t x * X.i t x / (X.s t x + X.i t x + X.r t x + epsilon)

/-- The weak susceptible-equation residual against a test function.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Theorem 3.1 and the
variational form following (3.15). -/
noncomputable def susceptibleResidual {d : ℕ} (M : Model d) (nu : Diffusivities d)
    (epsilon : ℝ) (X : State d) (v : ℝ → E d → ℝ) (p : ℝ × E d) : ℝ :=
  -X.s p.1 p.2 * timeDeriv v p.1 p.2 +
    (∑ j, nu 0 p.1 p.2 * X.Ds j p.1 p.2 * partialDeriv j (v p.1) p.2) +
    incidence M epsilon X p.1 p.2 * v p.1 p.2

/-- The weak infected-equation residual against a test function.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Theorem 3.1 and the
variational form following (3.15). -/
noncomputable def infectedResidual {d : ℕ} (M : Model d) (nu : Diffusivities d)
    (epsilon : ℝ) (X : State d) (v : ℝ → E d → ℝ) (p : ℝ × E d) : ℝ :=
  -X.i p.1 p.2 * timeDeriv v p.1 p.2 +
    (∑ j, (nu 1 p.1 p.2 * X.Di j p.1 p.2 -
      M.chi p.1 p.2 (X.i p.1 p.2) * X.Ds j p.1 p.2) * partialDeriv j (v p.1) p.2) +
    (M.removal * X.i p.1 p.2 - incidence M epsilon X p.1 p.2) * v p.1 p.2

/-- The weak removed-equation residual against a test function.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Theorem 3.1 and the
variational form following (3.15). -/
noncomputable def removedResidual {d : ℕ} (M : Model d) (nu : Diffusivities d)
    (X : State d) (v : ℝ → E d → ℝ) (p : ℝ × E d) : ℝ :=
  -X.r p.1 p.2 * timeDeriv v p.1 p.2 +
    (∑ j, nu 2 p.1 p.2 * X.Dr j p.1 p.2 * partialDeriv j (v p.1) p.2) -
    M.removal * X.i p.1 p.2 * v p.1 p.2

/-- Weak solution of the regularized system with incidence denominator `s + i + r + ε`.
At `ε = 0` this is the original chemotactic SIR system. The test functions may meet the spatial
boundary, so the three variational identities include the no-flux boundary conditions.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Theorem 3.1 and its
variational formulation; Theorem 3.2 for the limit system. -/
def IsWeakSolution {d : ℕ} (M : Model d) (nu : Diffusivities d) (epsilon : ℝ)
    (X : State d) : Prop :=
  HasWeakRegularity M X.s X.Ds ∧ HasWeakRegularity M X.i X.Di ∧
    HasWeakRegularity M X.r X.Dr ∧
    X.s 0 =ᵐ[volume.restrict M.Ω] M.s0 ∧ X.i 0 =ᵐ[volume.restrict M.Ω] M.i0 ∧
    X.r 0 =ᵐ[volume.restrict M.Ω] M.r0 ∧
    ∀ v, IsTimeTestFunction M.T v →
      IntegrableOn (susceptibleResidual M nu epsilon X v) M.Q ∧
      IntegrableOn (infectedResidual M nu epsilon X v) M.Q ∧
      IntegrableOn (removedResidual M nu X v) M.Q ∧
      (∫ p in M.Q, susceptibleResidual M nu epsilon X v p) = 0 ∧
      (∫ p in M.Q, infectedResidual M nu epsilon X v p) = 0 ∧
      (∫ p in M.Q, removedResidual M nu X v p) = 0

/-- The positivity and upper bound furnished by the existence theorem.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Theorem 3.2, (3.48). -/
def IsNonnegativeBounded {d : ℕ} (M : Model d) (sM : ℝ) (X : State d) : Prop :=
  ∀ᵐ p ∂(volume.restrict M.Q),
    0 ≤ X.s p.1 p.2 ∧ X.s p.1 p.2 ≤ sM ∧ 0 ≤ X.i p.1 p.2 ∧ 0 ≤ X.r p.1 p.2

/-- The initial susceptible density is bounded below by a positive constant, condition (3.53).

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), (3.53). -/
def InitialSusceptiblePositive {d : ℕ} (M : Model d) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂(volume.restrict M.Ω), c ≤ M.s0 x

/-- A space-time coefficient is almost everywhere constant on `Q`.

Source: introduced here to express the constant-`νs` hypothesis of Colli, Marinoschi, Rocca and
Viguerie, arXiv:2404.17506v2 (2025), Proposition 3.4, (3.58). -/
def IsConstantOnCylinder {d : ℕ} (M : Model d) (a : ℝ → E d → ℝ) : Prop :=
  ∃ c : ℝ, ∀ᵐ p ∂(volume.restrict M.Q), a p.1 p.2 = c

/-- The additional hypothesis `β ∈ L²(0,T;H¹(Ω))`.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), (3.58). -/
def BetaRegular {d : ℕ} (M : Model d) : Prop :=
  MemLqSobolev 2 1 2 M.T M.Ω M.beta

/-- The source's uniform Lipschitz hypothesis (3.65) on the chemotactic sensitivity.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), (3.65). -/
def ChiLipschitz {d : ℕ} (M : Model d) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ p ∂(volume.restrict M.Q), ∀ v w : ℝ, 0 ≤ v → 0 ≤ w →
    |M.chi p.1 p.2 v - M.chi p.1 p.2 w| ≤ L * |v - w|

/-- The additional susceptible regularity
`H¹(0,T;H¹(Ω)) ∩ L∞(0,T;H²(Ω))`, with the homogeneous Neumann condition.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025),
Proposition 3.4, (3.59). -/
def IsStrongSusceptible {d : ℕ} (M : Model d) (X : State d) : Prop :=
  MemH1TimeSobolev 1 M.T M.Ω X.s ∧ MemLqSobolev ∞ 2 2 M.T M.Ω X.s ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 M.T)), MemNeumannH2 M.Ω (X.s t)

/-- Equality of two weak states in `L²(Ω)` at every time in `[0,T]`.

Source: the equality notion used here for the uniqueness result of Colli, Marinoschi, Rocca and
Viguerie, arXiv:2404.17506v2 (2025), Theorem 3.5. -/
def SameState {d : ℕ} (M : Model d) (X Y : State d) : Prop :=
  ∀ t ∈ Icc 0 M.T, X.s t =ᵐ[volume.restrict M.Ω] Y.s t ∧
    X.i t =ᵐ[volume.restrict M.Ω] Y.i t ∧ X.r t =ᵐ[volume.restrict M.Ω] Y.r t

/-- The `L²(Q)` norm of `u n - v` tends to zero. When all these functions belong to `L²(Q)`, this is
strong convergence in `L²(Q)`.

Source: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025),
(3.51), (4.14) and (4.16). -/
def TendstoL2 {d : ℕ} (M : Model d) (u : ℕ → ℝ → E d → ℝ) (v : ℝ → E d → ℝ) : Prop :=
  Tendsto (fun n => eLpNorm (fun p : ℝ × E d => u n p.1 p.2 - v p.1 p.2) 2
    (volume.restrict M.Q)) atTop (𝓝 0)

/-- **Well-posedness of the chemotactic reaction–diffusion SIR model.** Let `1 ≤ d ≤ 3`, let
`Ω ⊆ ℝᵈ` be bounded and smooth, and let the model satisfy (3.1)–(3.6). Then:

1. there is a weak solution `(s,i,r)` with `0 ≤ s ≤ sM` and `i,r ≥ 0` almost everywhere, obtained
   as a strong `L²(Q)` limit of solutions, with the same bounds, of the systems with denominator
   `s + i + r + ε` as `ε ↓ 0`;
2. if `s0` is bounded below by a strictly positive constant, every weak solution with `0 ≤ s ≤ sM`
   and `i,r ≥ 0` almost everywhere has `s ≥ sm` almost everywhere for some constant `sm > 0`; if in
   addition `νs` is constant, `β ∈ L²(0,T;H¹(Ω))` and `s0 ∈ H²(Ω)` satisfies the Neumann condition,
   its susceptible component lies in `H¹(0,T;H¹(Ω)) ∩ L∞(0,T;H²(Ω))`;
3. under those additional hypotheses and the uniform Lipschitz condition on `χ`, the weak solution
   with `0 ≤ s ≤ sM` and `i,r ≥ 0` almost everywhere is unique;
4. if `s0` is bounded below by a strictly positive constant, `β ∈ L²(0,T;H¹(Ω))` and
   `s0,r0 ∈ H¹(Ω)`, then for positive constant susceptible and removed diffusivities decreasing
   monotonically to zero, every corresponding sequence of weak solutions with `0 ≤ s ≤ sM` and
   `i,r ≥ 0` almost everywhere has a subsequence converging strongly in `L²(Q)` to a
   weak solution of the limiting system with no susceptible or removed diffusion.

Sources: Colli, Marinoschi, Rocca and Viguerie, arXiv:2404.17506v2 (2025), Theorems 3.1–3.2,
Propositions 3.3–3.4, Theorem 3.5 and Theorem 4.1; published as *J. Nonlinear Sci.* 35 (2025),
28. -/
public theorem_wanted chemotacticSIR_wellPosed {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (M : Model d) {betaM chiM chi1M sM nuM nuMax : ℝ}
    (hM : M.Assumptions betaM chiM chi1M sM) (nu : Diffusivities d)
    (hnu : DiffusionAssumptions M nu nuM nuMax) :
    -- Existence as a limit of regularized nonnegative solutions.
    (∃ X : State d, IsWeakSolution M nu 0 X ∧ IsNonnegativeBounded M sM X ∧
      ∃ epsilon : ℕ → ℝ, ∃ Xepsilon : ℕ → State d,
        (∀ n, 0 < epsilon n) ∧ Tendsto epsilon atTop (𝓝 0) ∧
        (∀ n, IsWeakSolution M nu (epsilon n) (Xepsilon n) ∧
          IsNonnegativeBounded M sM (Xepsilon n)) ∧
        TendstoL2 M (fun n => (Xepsilon n).s) X.s ∧
        TendstoL2 M (fun n => (Xepsilon n).i) X.i ∧
        TendstoL2 M (fun n => (Xepsilon n).r) X.r) ∧
    -- Positive lower bound for the susceptible component.
    (InitialSusceptiblePositive M → ∀ X : State d, IsWeakSolution M nu 0 X →
      IsNonnegativeBounded M sM X →
      ∃ sm : ℝ, 0 < sm ∧ ∀ᵐ p ∂(volume.restrict M.Q), sm ≤ X.s p.1 p.2) ∧
    -- Strong susceptible regularity.
    (InitialSusceptiblePositive M → IsConstantOnCylinder M (nu 0) → BetaRegular M →
      MemNeumannH2 M.Ω M.s0 → ∀ X : State d, IsWeakSolution M nu 0 X →
        IsNonnegativeBounded M sM X → IsStrongSusceptible M X) ∧
    -- Uniqueness.
    (InitialSusceptiblePositive M → IsConstantOnCylinder M (nu 0) → BetaRegular M →
      MemNeumannH2 M.Ω M.s0 → ChiLipschitz M →
      ∀ X Y : State d, IsWeakSolution M nu 0 X → IsNonnegativeBounded M sM X →
        IsWeakSolution M nu 0 Y → IsNonnegativeBounded M sM Y → SameState M X Y) ∧
    -- Vanishing susceptible and removed diffusion.
    (InitialSusceptiblePositive M → BetaRegular M → MemSobolevOn 1 2 M.Ω M.s0 →
      MemSobolevOn 1 2 M.Ω M.r0 →
      ∀ (nus nur : ℕ → ℝ) (X : ℕ → State d),
        (∀ n, 0 < nus n ∧ 0 < nur n) → Antitone nus → Antitone nur →
        Tendsto nus atTop (𝓝 0) → Tendsto nur atTop (𝓝 0) →
        (∀ n, IsWeakSolution M (withOuterDiffusivities nu (nus n) (nur n)) 0 (X n) ∧
          IsNonnegativeBounded M sM (X n)) →
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ L : State d,
          IsWeakSolution M (withOuterDiffusivities nu 0 0) 0 L ∧
          TendstoL2 M (fun n => (X (k n)).s) L.s ∧
          TendstoL2 M (fun n => (X (k n)).i) L.i ∧
          TendstoL2 M (fun n => (X (k n)).r) L.r)

end WantedExt.Biology.Epidemiology.ChemotacticSIRWellPosednessWanted
