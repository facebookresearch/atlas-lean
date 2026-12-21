/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.SobolevMorrey

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chemotherapy in a nonlocal transport model of solid tumour growth

The model of Bouhamidi, El Harraki and Melouani for a solid tumour under chemotherapy on
`[0, T] × ℝᴺ`. The tumour cell density `p(t, x)` moves with a nonlocal velocity, proliferates and is
killed by the drug, whose concentration `d(t, x)` diffuses and is supplied at the infusion rate
`I(t)`:

  `∂ₜp + div(V[w_p] p) = F(p) - C(d, p)`,   `∂ₜd - div(D(x) ∇d) = Γ(I(t), d)`,

with `p(0) = p₀`, `d(0) = d₀` and `w_p(t, x) = ∫_Ω K(x, y) p(t, y) dy`. The infusion rate is chosen
in `U_ad = {u ∈ L^∞(0, T) : 0 ≤ u(t) ≤ M_tol a.e.}` to minimize

  `J(I) = ∫₀ᵀ [α ∫_{ℝᴺ} p(t, x) dx + β I(t)²] dt + γ ∫_{ℝᴺ} p(T, x) dx`.

This module defines

* `Model`, the data of the model, and `Model.Assumptions` and `Model.OptimalityAssumptions`, the
  source's assumptions (A1)–(A9) and (A10)–(A12), with (A4) and (A7) in the form described under
  "Deviations from the source" and the added bound (A10′);
* the nonlocal functional `Model.nonlocalField` (`w_p`), the transport velocity
  `Model.transportVelocity` (`V[w_p]`), the admissible controls `Model.admissibleControls`
  (`U_ad`), the objective `Model.cost` (`J`) and the clipped dose `doseProjection`;
* the solution concepts: `Model.IsState`, a weak solution of the state system in
  `C([0, T]; L¹) × C([0, T]; H¹)`, and `Model.IsAdjointState`, a weak solution of the backward
  adjoint system with `q` bounded in `L^∞` and weak-* continuous in time and `r ∈ C([0, T]; H¹)`,
  built on space–time test functions
  (`IsCylinderTestFunction` with `U = ℝᴺ`), weak gradients (`IsWeakGradient`, `weakGradient`), the
  Sobolev spaces `W^{k,p}(ℝᴺ)` of `MathlibExt.Analysis.SobolevMorrey` (`MemSobolevWk`;
  `H^k = W^{k,2}`), the `H¹` norm `h1Norm`, and the classes `C_bᵏ` (`IsCb`);

and proves the structural facts the optimal control problem rests on: `U_ad` is convex and
contains `0`, the cost is nonnegative and monotone in the tumour density, the nonlocal functional
is linear and bounded by the `L¹` norm, locally integrable weak gradients are unique almost
everywhere, the quadratic toxicity term has Gâteaux derivative `∫ 2 β I h`, and the
variational inequality `∫₀ᵀ (2 β I*(t) + a(t)) (v(t) - I*(t)) dt ≥ 0` for all `v ∈ U_ad` holds
exactly when `I*(t) = max(0, min(M_tol, -a(t) / (2 β)))` for almost every `t`.

## Conventions

Functions of `(t, x)` are curried, `p : ℝ → Space N → ℝ`, and only their values for `t ∈ [0, T]`
matter. Integrals are Lebesgue (Bochner) integrals, taken to be `0` when the integrand is not
integrable; the solution concepts require the integrability that makes each integral meaningful.
Conditions "almost everywhere" refer to Lebesgue measure on `[0, T]` (written `(0, T]`, a null
set apart) or on `ℝᴺ`. Derivatives of the model's functions are classical derivatives (`deriv`,
`fderiv`); the derivative of a function where it is not differentiable is `0`, but the
assumptions that use derivatives make the functions continuously differentiable.

## Deviations from the source

* The source's (A4) and (A7) bound `Γ(I(t), d(t, x))` by `g(x) (1 + |I(t)| + |d(t, x)|)` with
  `g ∈ L²(ℝᴺ) ∩ L^∞(ℝᴺ)`, and `F(p(t, x)) - C(d(t, x), p(t, x))` by `h(x) (1 + |p(t, x)|)` with
  `h ∈ L¹(ℝᴺ) ∩ L^∞(ℝᴺ)`, for the solution itself. `Model.Assumptions` asks instead that
  `Γ(I, 0) = 0` and `F(0) = C(d, 0)` for all `I` and `d`, and that `Γ` and `C` be continuous (the
  continuity the source's proof of Theorem 3.2 uses).
* `Model.OptimalityAssumptions` adds (A10′): `|∂₁Γ(I, d)| ≤ L |d|` and `|∂₁C(d, p)| ≤ L |p|` for a
  constant `L`.
* `Model.IsAdjointState` asks the adjoint variable `q` to be bounded in `L^∞(ℝᴺ)` uniformly in time
  and weak-* continuous in time, where the source writes `q ∈ C([0, T]; L^∞(ℝᴺ))`.

## References

* A. Bouhamidi, I. El Harraki, Y. Melouani, *Optimal Control of Medical Drug in a Nonlocal Model of
  Solid Tumor Growth*, arXiv:2503.09208 (2025), <https://doi.org/10.48550/arXiv.2503.09208>:
  model (1)–(4), Assumptions (A1)–(A12), Theorems 3.1, 3.2, 4.1, 4.2, Lemmas 3.1, 4.1–4.3,
  adjoint system (48) and Corollary 4.1. Published as Y. Melouani, A. Bouhamidi, I. El Harraki,
  *Optimal control of medical drug in a nonlocal model of solid tumor growth*, J. Math. Anal.
  Appl. 560 (2026), 130573, <https://doi.org/10.1016/j.jmaa.2026.130573>; locators refer to the
  arXiv version.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (MemSobolevWk)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsCylinderTestFunction)

@[expose] public section

namespace Domains.Biology.CancerGenomics.NonlocalChemotherapy

/-- **Euclidean space of the tumour model.** The spatial domain `ℝᴺ` of the nonlocal tumour
model, as the Euclidean space `EuclideanSpace ℝ (Fin N)` with its Lebesgue measure. -/
abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- **Nonlocal tumour–chemotherapy model.** The data of the model of Bouhamidi, El Harraki and
Melouani on `[0, T] × ℝᴺ` (`Space N`):

  `∂ₜp + div(V[w_p] p) = F(p) - C(d, p)`,   `∂ₜd - div(D(x) ∇d) = Γ(I(t), d)`,
  `p(0) = p₀`, `d(0) = d₀`,   `w_p(t, x) = ∫_Ω K(x, y) p(t, y) dy`,

for the tumour cell density `p` and the drug concentration `d`, with time horizon `T`, maximal
tolerated infusion rate `M_tol` (`Mtol`), domain of nonlocal sensitivity `Ω ⊆ ℝᴺ`, interaction
kernel `K`, velocity profile `V : ℝ → ℝᴺ`, proliferation rate `F`, drug-induced death rate
`C(d, p)`, diffusion coefficient `D`, drug supply `Γ(I, d)`, initial data `p₀`, `d₀`, and the
weights `α`, `β`, `γ` of the cost `J`. The structure carries data only: the source's assumptions
are `Model.Assumptions` and `Model.OptimalityAssumptions`. -/
structure Model (N : ℕ) where
  /-- The time horizon `T`. -/
  T : ℝ
  /-- The maximal tolerated infusion rate `M_tol`. -/
  Mtol : ℝ
  /-- The domain of nonlocal sensitivity `Ω`. -/
  Ω : Set (Space N)
  /-- The interaction kernel `K(x, y)`. -/
  K : Space N → Space N → ℝ
  /-- The velocity profile `V`, evaluated at the nonlocal field `w_p`. -/
  V : ℝ → Space N
  /-- The proliferation rate `F(p)`. -/
  F : ℝ → ℝ
  /-- The drug-induced death rate `C(d, p)`. -/
  C : ℝ → ℝ → ℝ
  /-- The diffusion coefficient `D(x)`. -/
  D : Space N → ℝ
  /-- The drug supply `Γ(I, d)` at infusion rate `I` and drug concentration `d`. -/
  Γ : ℝ → ℝ → ℝ
  /-- The initial tumour cell density `p₀`. -/
  p₀ : Space N → ℝ
  /-- The initial drug concentration `d₀`. -/
  d₀ : Space N → ℝ
  /-- The weight `α` of the cumulative tumour burden. -/
  α : ℝ
  /-- The weight `β` of the toxicity of the infusion. -/
  β : ℝ
  /-- The weight `γ` of the final tumour size. -/
  γ : ℝ

/-- **Bounded `Cᵏ` functions.** `f` is `k` times continuously differentiable and each of its
iterated derivatives of order `i ≤ k` is bounded: `f ∈ C_bᵏ`, as in the source's spaces
`C_b¹(ℝᴺ)` and `C_b²`. -/
def IsCb {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : ℕ) (f : E → F) : Prop :=
  ContDiff ℝ k f ∧ ∀ i : ℕ, i ≤ k → ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B

/-- **Weak gradient on `ℝᴺ`.** `G : ℝᴺ → ℝᴺ` is the weak gradient of `u : ℝᴺ → ℝ` when
`∫ u ∇ψ = -∫ ψ G` for every `C^∞` compactly supported `ψ`, the integrals being Bochner integrals
in `ℝᴺ` (componentwise, `∫ u ∂ᵢψ = -∫ Gᵢ ψ`). -/
def IsWeakGradient {N : ℕ} (u : Space N → ℝ) (G : Space N → Space N) : Prop :=
  ∀ ψ : Space N → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ x, u x • gradient ψ x = -∫ x, ψ x • G x

/-- **Weak gradient.** A locally integrable weak gradient of `u` when one exists
(`IsWeakGradient`), and `0` otherwise. -/
noncomputable def weakGradient {N : ℕ} (u : Space N → ℝ) : Space N → Space N :=
  open Classical in
  if h : ∃ G, IsWeakGradient u G ∧ LocallyIntegrable G volume then h.choose else 0

/-- **Weak gradients are unique almost everywhere.** If `G₁` and `G₂` are locally integrable weak
gradients of `u` (`IsWeakGradient`), then `G₁ = G₂` almost everywhere on `ℝᴺ`. -/
theorem IsWeakGradient.ae_eq {N : ℕ} {u : Space N → ℝ} {G₁ G₂ : Space N → Space N}
    (h₁ : IsWeakGradient u G₁) (h₂ : IsWeakGradient u G₂) (hG₁ : LocallyIntegrable G₁)
    (hG₂ : LocallyIntegrable G₂) : G₁ =ᵐ[volume] G₂ := by
  have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG₁.sub hG₂) fun ψ hψ hψc => by
    have i₁ := hG₁.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    have i₂ := hG₂.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub i₁ i₂, sub_eq_zero, ← neg_inj, ← h₁ ψ hψ hψc, ← h₂ ψ hψ hψc]
  filter_upwards [h] with x hx
  exact sub_eq_zero.1 hx

/-- **The chosen weak gradient is a weak gradient.** If `u` has a locally integrable weak
gradient `G`, then `weakGradient u = G` almost everywhere on `ℝᴺ`. -/
theorem weakGradient_ae_eq {N : ℕ} {u : Space N → ℝ} {G : Space N → Space N}
    (hG : IsWeakGradient u G) (h2 : LocallyIntegrable G volume) :
    weakGradient u =ᵐ[volume] G := by
  have hex : ∃ G, IsWeakGradient u G ∧ LocallyIntegrable G volume := ⟨G, hG, h2⟩
  have hspec := hex.choose_spec
  have hw : weakGradient u = hex.choose := by
    unfold weakGradient
    simp [hex]
  rw [hw]
  exact hspec.1.ae_eq hG hspec.2 h2

/-- **`H¹(ℝᴺ)` norm.** `‖u‖_{H¹} = (‖u‖²_{L²} + ‖∇u‖²_{L²})^{1/2}`, with the weak gradient
`weakGradient u`; for `u ∉ H¹(ℝᴺ)` the value carries no meaning. -/
noncomputable def h1Norm {N : ℕ} (u : Space N → ℝ) : ℝ :=
  √((eLpNorm u 2 volume).toReal ^ 2 + (eLpNorm (weakGradient u) 2 volume).toReal ^ 2)

/-- **Essentially bounded control on `(0, T)`.** `u` is a.e. strongly measurable on `(0, T]` and
bounded almost everywhere there: `u ∈ L^∞(0, T)`. -/
def IsEssBoundedOn (T : ℝ) (u : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) ∧
    ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioc 0 T), |u t| ≤ B

/-- **Clipped dose.** `max(0, min(M, -a / (2 β)))`: the unconstrained minimizer `-a / (2 β)` of
`β u² + a u` clipped to the dose range `[0, M]`. -/
noncomputable def doseProjection (M β a : ℝ) : ℝ :=
  max 0 (min M (-a / (2 * β)))

/-- **Classical divergence.** `div f(x) = tr Df(x)`, the trace of the derivative of a vector field
`f : ℝᴺ → ℝᴺ` (`0` where `f` is not differentiable). -/
noncomputable def divergence {N : ℕ} (f : Space N → Space N) (x : Space N) : ℝ :=
  LinearMap.trace ℝ (Space N) (fderiv ℝ f x : Space N →ₗ[ℝ] Space N)

namespace Model

variable {N : ℕ} (M : Model N)

/-- **Nonlocal sensing functional.** `w_p(x) = ∫_Ω K(x, y) p(y) dy`, the convolution-type
functional through which a tumour cell at `x` senses the density `p` on the domain of nonlocal
sensitivity `Ω` (the source's (3)), for a density `p` at one time. -/
noncomputable def nonlocalField (p : Space N → ℝ) (x : Space N) : ℝ :=
  ∫ y in M.Ω, M.K x y * p y

/-- **Nonlocal transport velocity.** The velocity `V[w_p](x) = V(w_p(x))` of the tumour cells
at `x` for the density `p` at one time. -/
noncomputable def transportVelocity (p : Space N → ℝ) (x : Space N) : Space N :=
  M.V (M.nonlocalField p x)

/-- **Admissible infusion rates.** `U_ad = {u ∈ L^∞(0, T) : 0 ≤ u(t) ≤ M_tol a.e. t ∈ [0, T]}`
(the source's (1)): functions a.e. strongly measurable on `(0, T]` with values in `[0, M_tol]`
almost everywhere there. -/
def admissibleControls : Set (ℝ → ℝ) :=
  {u | AEStronglyMeasurable u (volume.restrict (Ioc 0 M.T)) ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 M.T), u t ∈ Icc 0 M.Mtol}

/-- **Cost of an infusion schedule.** For the infusion rate `I` and the tumour density `p`,
`J = ∫₀ᵀ [α ∫_{ℝᴺ} p(t, x) dx + β I(t)²] dt + γ ∫_{ℝᴺ} p(T, x) dx` (the source's (4)): the
cumulative tumour burden, the toxicity of the infusion and the final tumour size. Evaluated at the
state `p` of `I` (`Model.IsState`) it is the objective `J(I)`. -/
noncomputable def cost (I : ℝ → ℝ) (p : ℝ → Space N → ℝ) : ℝ :=
  (∫ t in (0)..M.T, (M.α * (∫ x, p t x) + M.β * I t ^ 2)) + M.γ * ∫ x, p M.T x

/-- **Weak state of the tumour–drug system.** `(p, d)` is a weak solution on `[0, T]` of

  `∂ₜp + div(V[w_p] p) = F(p) - C(d, p)`,   `∂ₜd - div(D(x) ∇d) = Γ(I(t), d)`,

with `p(0) = p₀`, `d(0) = d₀`, in `C([0, T]; L¹(ℝᴺ)) × C([0, T]; H¹(ℝᴺ))`:

* `p(t) ∈ L¹(ℝᴺ)` for `t ∈ [0, T]`, continuous in `L¹`: `∫ |p(s) - p(t)| → 0` as `s → t` in
  `[0, T]`;
* `d(t) ∈ H¹(ℝᴺ) = W^{1,2}(ℝᴺ)` (`MemSobolevWk 1 2`) for `t ∈ [0, T]`, continuous in `H¹`:
  `‖d(s) - d(t)‖_{H¹} → 0`;
* `p(0) = p₀` and `d(0) = d₀` almost everywhere;
* for every space–time test function `φ` on `(0, T) × ℝᴺ` (`IsCylinderTestFunction`),
  `∫₀ᵀ ∫ [p ∂ₜφ + p V[w_p] · ∇ₓφ + (F(p) - C(d, p)) φ] dx dt = 0` and
  `∫₀ᵀ ∫ [d ∂ₜφ - D ∇d · ∇ₓφ + Γ(I(t), d) φ] dx dt = 0`, with `∇d` the weak gradient. -/
def IsState (I : ℝ → ℝ) (p d : ℝ → Space N → ℝ) : Prop :=
  (∀ t ∈ Icc 0 M.T, Integrable (p t) ∧ MemSobolevWk 1 2 (d t)) ∧
  (∀ t ∈ Icc 0 M.T, Tendsto (fun s => ∫ x, |p s x - p t x|) (𝓝[Icc 0 M.T] t) (𝓝 0) ∧
    Tendsto (fun s => h1Norm (d s - d t)) (𝓝[Icc 0 M.T] t) (𝓝 0)) ∧
  p 0 =ᵐ[volume] M.p₀ ∧ d 0 =ᵐ[volume] M.d₀ ∧
  ∀ φ : ℝ → Space N → ℝ, IsCylinderTestFunction M.T univ φ →
    (∫ t in (0)..M.T, ∫ x, (p t x * deriv (fun s => φ s x) t +
        p t x * ⟪M.transportVelocity (p t) x, gradient (φ t) x⟫ +
        (M.F (p t x) - M.C (d t x) (p t x)) * φ t x)) = 0 ∧
    (∫ t in (0)..M.T, ∫ x, (d t x * deriv (fun s => φ s x) t -
        M.D x * ⟪weakGradient (d t) x, gradient (φ t) x⟫ + M.Γ (I t) (d t x) * φ t x)) = 0

/-- **Transposed nonlocal adjoint term.** For the state `p` at one time and the adjoint variable
`q` at that time, `∫_Ω q(y) div_y(p(y) V'(w_p(y)) K(y, x)) dy`, with the divergence of the
product expanded as `∇p(y) · V'(w_p(y)) K(y, x) + p(y) div_y(V'(w_p(y)) K(y, x))` (`∇p` the weak
gradient, `V'` the derivative of `V`): the right-hand side of the source's (51), which the source
obtains from the nonlocal term `-∫_Ω K(y, x) (p V'[w_p] · ∇q)(y) dy` of the adjoint system (48) by
an integration by parts in `y`. -/
noncomputable def adjointNonlocalTerm (p q : Space N → ℝ) (x : Space N) : ℝ :=
  ∫ y in M.Ω, q y * (M.K y x * ⟪weakGradient p y, deriv M.V (M.nonlocalField p y)⟫ +
    p y * divergence (fun z => M.K z x • deriv M.V (M.nonlocalField p z)) y)

/-- **Weak adjoint state.** For the control `I` and its state `(p, d)`, `(q, r)` is a weak
solution on `[0, T]` of the backward adjoint system

  `-∂ₜq - V[w_p] · ∇q - ∫_Ω K(y, x) (p V'[w_p] · ∇q)(t, y) dy - g(d, p) q = α`,
  `-∂ₜr - div(D(x) ∇r) - ∂₂Γ(I, d) r = -∂₁C(d, p) q`,   `q(T) = γ`, `r(T) = 0`,

with `g(d, p) = F'(p) - ∂₂C(d, p)`:

* `q(t) ∈ L^∞(ℝᴺ)` for `t ∈ [0, T]`, with `‖q(t)‖_∞ ≤ B` for a constant `B`, and weak-* continuous:
  `∫ q(s) ψ → ∫ q(t) ψ` as `s → t` in `[0, T]`, for every integrable `ψ`;
* `r(t) ∈ H¹(ℝᴺ)` for `t ∈ [0, T]`, continuous in `H¹`;
* `q(T) = γ` and `r(T) = 0` almost everywhere;
* for every space–time test function `φ` on `(0, T) × ℝᴺ`, writing `V = V[w_p]`,
  `∫₀ᵀ ∫ [q ∂ₜφ + q div(V φ) + 𝒩q φ - g(d, p) q φ - α φ] dx dt = 0` and
  `∫₀ᵀ ∫ [r ∂ₜφ + D ∇r · ∇ₓφ - ∂₂Γ(I, d) r φ + ∂₁C(d, p) q φ] dx dt = 0`, where
  `𝒩q = Model.adjointNonlocalTerm` is the nonlocal term moved onto `q` by integration by parts
  (the source's (51)), and `q div(V φ)` comes from `-V · ∇q` in the same way.

Here `∂₁`, `∂₂` are derivatives in the first and second argument. -/
def IsAdjointState (I : ℝ → ℝ) (p d q r : ℝ → Space N → ℝ) : Prop :=
  (∀ t ∈ Icc 0 M.T, MemLp (q t) ⊤ ∧ MemSobolevWk 1 2 (r t)) ∧
  (∃ B : ℝ, ∀ t ∈ Icc 0 M.T, ∀ᵐ x ∂volume, |q t x| ≤ B) ∧
  (∀ t ∈ Icc 0 M.T,
    (∀ ψ : Space N → ℝ, Integrable ψ →
      Tendsto (fun s => ∫ x, q s x * ψ x) (𝓝[Icc 0 M.T] t) (𝓝 (∫ x, q t x * ψ x))) ∧
    Tendsto (fun s => h1Norm (r s - r t)) (𝓝[Icc 0 M.T] t) (𝓝 0)) ∧
  q M.T =ᵐ[volume] (fun _ => M.γ) ∧ r M.T =ᵐ[volume] 0 ∧
  ∀ φ : ℝ → Space N → ℝ, IsCylinderTestFunction M.T univ φ →
    (∫ t in (0)..M.T, ∫ x, (q t x * deriv (fun s => φ s x) t +
        q t x * divergence (fun z => φ t z • M.transportVelocity (p t) z) x +
        M.adjointNonlocalTerm (p t) (q t) x * φ t x -
        (deriv M.F (p t x) - deriv (M.C (d t x)) (p t x)) * q t x * φ t x -
        M.α * φ t x)) = 0 ∧
    (∫ t in (0)..M.T, ∫ x, (r t x * deriv (fun s => φ s x) t +
        M.D x * ⟪weakGradient (r t) x, gradient (φ t) x⟫ -
        deriv (M.Γ (I t)) (d t x) * r t x * φ t x +
        deriv (fun a => M.C a (p t x)) (d t x) * q t x * φ t x)) = 0

/-- **Assumptions (A1)–(A9) of the nonlocal tumour model.**

* (A1) `D ∈ C_b¹(ℝᴺ)` and `D₀ ≤ D(x) ≤ D₁` for constants `D₀, D₁ > 0`;
* (A2) `d₀ ∈ H²(ℝᴺ) ∩ L^∞(ℝᴺ)`;
* (A3) `Γ` is Lipschitz in its second variable, with one constant for all values of the first;
* (A4) `Γ(I, 0) = 0` for every `I`, and `Γ` is continuous;
* (A5) `p₀ ∈ L^∞(ℝᴺ) ∩ W^{1,1}(ℝᴺ)`;
* (A6) `F` is Lipschitz and `C` is Lipschitz in its second variable, with one constant for all
  values of the first;
* (A7) `F(0) = C(d, 0)` for every `d`, and `C` is continuous;
* (A8) `K ∈ C_b²(ℝᴺ × ℝᴺ) ∩ L¹(ℝᴺ × ℝᴺ)`;
* (A9) `V ∈ C_b²(ℝ; ℝᴺ)`;

and the domain of nonlocal sensitivity `Ω` is measurable. The source states (A4) and (A7) as
bounds along the solution, `|Γ(I(t), d(t, x))| ≤ g(x) (1 + |I(t)| + |d(t, x)|)` with
`g ∈ L²(ℝᴺ) ∩ L^∞(ℝᴺ)` and `|F(p(t, x)) - C(d(t, x), p(t, x))| ≤ h(x) (1 + |p(t, x)|)` with
`h ∈ L¹(ℝᴺ) ∩ L^∞(ℝᴺ)`; the forms above replace them. -/
def Assumptions : Prop :=
  MeasurableSet M.Ω ∧
  (IsCb 1 M.D ∧ ∃ D₀ D₁ : ℝ, 0 < D₀ ∧ 0 < D₁ ∧ ∀ x, D₀ ≤ M.D x ∧ M.D x ≤ D₁) ∧
  (MemSobolevWk 2 2 M.d₀ ∧ MemLp M.d₀ ⊤) ∧
  (∃ L : NNReal, ∀ a, LipschitzWith L (M.Γ a)) ∧
  ((∀ a, M.Γ a 0 = 0) ∧ Continuous (Function.uncurry M.Γ)) ∧
  (MemLp M.p₀ ⊤ ∧ MemSobolevWk 1 1 M.p₀) ∧
  ((∃ L : NNReal, LipschitzWith L M.F) ∧ ∃ L : NNReal, ∀ a, LipschitzWith L (M.C a)) ∧
  ((∀ a, M.F 0 = M.C a 0) ∧ Continuous (Function.uncurry M.C)) ∧
  (IsCb 2 (Function.uncurry M.K) ∧ Integrable (Function.uncurry M.K)) ∧
  IsCb 2 M.V

/-- **Assumptions (A10)–(A12) of the nonlocal tumour model**, used for the optimality system:

* (A10) `F ∈ C_b¹(ℝ)`, `C ∈ C_b¹(ℝ × ℝ)` and `Γ ∈ C_b¹(ℝ × ℝ)`;
* (A10′) there is `L` with `|∂₁Γ(I, d)| ≤ L |d|` and `|∂₁C(d, p)| ≤ L |p|` for all values of the
  arguments (an addition to the source's assumptions);
* (A11) `K(x, y) = 0` for all `x ∈ ∂Ω` and `y ∈ Ω`;
* (A12) `V(0) = 0` and `V'(0) = 0`. -/
def OptimalityAssumptions : Prop :=
  (IsCb 1 M.F ∧ IsCb 1 (Function.uncurry M.C) ∧ IsCb 1 (Function.uncurry M.Γ)) ∧
  (∃ L : ℝ, ∀ a b,
    |deriv (fun a => M.Γ a b) a| ≤ L * |b| ∧ |deriv (fun a => M.C a b) a| ≤ L * |b|) ∧
  (∀ x ∈ frontier M.Ω, ∀ y ∈ M.Ω, M.K x y = 0) ∧
  (M.V 0 = 0 ∧ deriv M.V 0 = 0)

/-- **The admissible infusion rates form a convex set.** For `u, v ∈ U_ad` and `a, b ≥ 0` with
`a + b = 1`, `a u + b v ∈ U_ad`: the convexity of `U_ad` that makes `I* + ε (v - I*)` admissible
in the source's proof of Theorem 4.2. -/
theorem convex_admissibleControls : Convex ℝ M.admissibleControls := by
  intro u hu v hv a b ha hb hab
  refine ⟨(hu.1.const_smul a).add (hv.1.const_smul b), ?_⟩
  filter_upwards [hu.2, hv.2] with t h₁ h₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mem_Icc] at h₁ h₂ ⊢
  constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **Zero infusion is admissible.** For `M_tol ≥ 0`, the schedule `I ≡ 0` lies in `U_ad`, so
`U_ad` is nonempty. -/
theorem zero_mem_admissibleControls (hM : 0 ≤ M.Mtol) : (0 : ℝ → ℝ) ∈ M.admissibleControls :=
  ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => ⟨le_rfl, hM⟩⟩

/-- **The cost is nonnegative.** If `T ≥ 0`, the weights `α, β, γ ≥ 0` and the tumour density
`p` is nonnegative, then `J = ∫₀ᵀ [α ∫ p(t) + β I(t)²] dt + γ ∫ p(T) ≥ 0` (the lower bound used
in the source's proof of Theorem 3.2). -/
theorem cost_nonneg (hT : 0 ≤ M.T) (hα : 0 ≤ M.α) (hβ : 0 ≤ M.β) (hγ : 0 ≤ M.γ)
    (I : ℝ → ℝ) {p : ℝ → Space N → ℝ} (hp : ∀ t x, 0 ≤ p t x) : 0 ≤ M.cost I p := by
  unfold cost
  refine add_nonneg (intervalIntegral.integral_nonneg hT fun t _ => ?_) ?_
  · have h₁ : 0 ≤ M.α * ∫ x, p t x := mul_nonneg hα (integral_nonneg (hp t))
    have h₂ : 0 ≤ M.β * I t ^ 2 := mul_nonneg hβ (sq_nonneg _)
    linarith
  · exact mul_nonneg hγ (integral_nonneg (hp M.T))

/-- **The cost is monotone in the tumour density.** If `T ≥ 0`, `α, γ ≥ 0`, `p ≤ p'`
pointwise, `p(t)` and `p'(t)` are integrable for every `t`, and both integrands
`t ↦ α ∫ p(t) + β I(t)²` are integrable on `[0, T]`, then `J(I, p) ≤ J(I, p')`. -/
theorem cost_mono (hT : 0 ≤ M.T) (hα : 0 ≤ M.α) (hγ : 0 ≤ M.γ) (I : ℝ → ℝ)
    {p p' : ℝ → Space N → ℝ} (hle : ∀ t x, p t x ≤ p' t x) (hp : ∀ t, Integrable (p t))
    (hp' : ∀ t, Integrable (p' t))
    (hi : IntervalIntegrable (fun t => M.α * (∫ x, p t x) + M.β * I t ^ 2) volume 0 M.T)
    (hi' : IntervalIntegrable (fun t => M.α * (∫ x, p' t x) + M.β * I t ^ 2) volume 0 M.T) :
    M.cost I p ≤ M.cost I p' := by
  unfold cost
  refine add_le_add (intervalIntegral.integral_mono_on hT hi hi' fun t _ => ?_)
    (mul_le_mul_of_nonneg_left (integral_mono (hp M.T) (hp' M.T) (hle M.T)) hγ)
  have h₁ := mul_le_mul_of_nonneg_left (integral_mono (hp t) (hp' t) (hle t)) hα
  linarith

/-- **Linearity of the nonlocal functional.** If `y ↦ K(x, y) p(y)` and `y ↦ K(x, y) q(y)` are
integrable on `Ω`, then `w_{p + c q}(x) = w_p(x) + c w_q(x)`: the identity
`w_{p + ε ξ} = w_p + ε w_ξ` of the source's linearization (proof of Lemma 4.2). -/
theorem nonlocalField_add_smul {p q : Space N → ℝ} {x : Space N} (c : ℝ)
    (hp : IntegrableOn (fun y => M.K x y * p y) M.Ω)
    (hq : IntegrableOn (fun y => M.K x y * q y) M.Ω) :
    M.nonlocalField (p + c • q) x = M.nonlocalField p x + c * M.nonlocalField q x := by
  unfold nonlocalField
  have : (fun y => M.K x y * (p + c • q) y) =
      fun y => M.K x y * p y + c * (M.K x y * q y) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, integral_add hp (hq.const_mul c), integral_const_mul]

/-- **The nonlocal functional is bounded by the `L¹` norm.** If `|K(x, y)| ≤ B` for all `y` and
`p` is integrable, then `|w_p(x)| ≤ B ∫_{ℝᴺ} |p|`. -/
theorem abs_nonlocalField_le {p : Space N → ℝ} {x : Space N} {B : ℝ}
    (hK : ∀ y, |M.K x y| ≤ B) (hp : Integrable p) :
    |M.nonlocalField p x| ≤ B * ∫ y, |p y| := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hK x)
  unfold nonlocalField
  calc |∫ y in M.Ω, M.K x y * p y| ≤ ∫ y in M.Ω, B * |p y| := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (g := fun y => B * |p y|)
          (hp.abs.const_mul B).integrableOn (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hK y) (abs_nonneg _)
    _ = B * ∫ y in M.Ω, |p y| := integral_const_mul B _
    _ ≤ B * ∫ y, |p y| := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hp.abs (Eventually.of_forall fun y => abs_nonneg _)) hB

end Model

/-- **The clipped dose lies in the dose range.** For `M ≥ 0`,
`max(0, min(M, -a / (2 β))) ∈ [0, M]`. -/
theorem doseProjection_mem_Icc {M : ℝ} (hM : 0 ≤ M) (β a : ℝ) :
    doseProjection M β a ∈ Icc 0 M :=
  ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩

/-- **Pointwise optimality of the clipped dose.** For `M ≥ 0` and `β > 0`, the clipped dose
`P = max(0, min(M, -a / (2 β)))` satisfies `(2 β P + a) (u - P) ≥ 0` for every `u ∈ [0, M]`:
it minimizes the convex function `β u² + a u` on `[0, M]`. -/
theorem doseProjection_variationalInequality {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 < β) (a : ℝ)
    {u : ℝ} (hu : u ∈ Icc 0 M) :
    0 ≤ (2 * β * doseProjection M β a + a) * (u - doseProjection M β a) := by
  have ha : a = -(2 * β) * (-a / (2 * β)) := by field_simp
  set c := -a / (2 * β)
  have key : (2 * β * doseProjection M β a + a) * (u - doseProjection M β a) =
      2 * β * ((doseProjection M β a - c) * (u - doseProjection M β a)) := by
    rw [ha]; ring
  rw [key]
  refine mul_nonneg (by positivity) ?_
  unfold doseProjection
  rcases le_total c 0 with hc | hc
  · rw [min_eq_right (hc.trans hM), max_eq_left hc]
    nlinarith [hu.1]
  · rcases le_total c M with hcM | hcM
    · rw [min_eq_right hcM, max_eq_right hc]
      simp
    · rw [min_eq_left hcM, max_eq_right hM]
      nlinarith [hu.2]

/-- **Gâteaux derivative of the toxicity term.** If `I²`, `I h` and `h²` are integrable on
`(0, T]`, then `ε ↦ ∫₀ᵀ β (I(t) + ε h(t))² dt` has derivative `∫₀ᵀ 2 β I(t) h(t) dt` at
`ε = 0`: the term `2 β I h` of the derivative of the cost (the source's (45) and (47), from
`((I + ε h)² - I²) / ε = 2 I h + ε h²`). -/
theorem hasDerivAt_toxicity {T β : ℝ} {I h : ℝ → ℝ} (hI : IntegrableOn (fun t => I t ^ 2) (Ioc 0 T))
    (hIh : IntegrableOn (fun t => I t * h t) (Ioc 0 T))
    (hh : IntegrableOn (fun t => h t ^ 2) (Ioc 0 T)) :
    HasDerivAt (fun ε => ∫ t in Ioc 0 T, β * (I t + ε * h t) ^ 2)
      (∫ t in Ioc 0 T, 2 * β * I t * h t) 0 := by
  set A := ∫ t in Ioc 0 T, I t ^ 2
  set B := ∫ t in Ioc 0 T, I t * h t
  set C := ∫ t in Ioc 0 T, h t ^ 2
  have hfun : (fun ε => ∫ t in Ioc 0 T, β * (I t + ε * h t) ^ 2) =
      fun ε => β * A + 2 * β * B * ε + β * C * ε ^ 2 := by
    funext ε
    have : (fun t => β * (I t + ε * h t) ^ 2) =
        fun t => β * I t ^ 2 + 2 * β * ε * (I t * h t) + β * ε ^ 2 * h t ^ 2 := by
      funext t; ring
    rw [this, integral_add (f := fun t => β * I t ^ 2 + 2 * β * ε * (I t * h t))
      (g := fun t => β * ε ^ 2 * h t ^ 2) ((hI.const_mul β).add (hIh.const_mul _))
      (hh.const_mul _), integral_add (f := fun t => β * I t ^ 2)
      (g := fun t => 2 * β * ε * (I t * h t)) (hI.const_mul β) (hIh.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hval : ∫ t in Ioc 0 T, 2 * β * I t * h t = 2 * β * B := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [hfun, hval]
  have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * β * B)).const_add (β * A)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (β * C))
  convert hd using 1
  · funext ε; simp
  · simp

namespace Model

variable {N : ℕ} (M : Model N)

private theorem integrable_of_admissible {a u v : ℝ → ℝ}
    (ha : IntegrableOn a (Ioc 0 M.T)) (hu : u ∈ M.admissibleControls)
    (hv : v ∈ M.admissibleControls) :
    Integrable (fun t => (2 * M.β * u t + a t) * (v t - u t)) (volume.restrict (Ioc 0 M.T)) ∧
      Integrable (fun t => (u t - v t) ^ 2) (volume.restrict (Ioc 0 M.T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 M.T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hbd : ∀ᵐ t ∂volume.restrict (Ioc 0 M.T), |v t - u t| ≤ M.Mtol := by
    filter_upwards [hu.2, hv.2] with t h₁ h₂
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hu' : Integrable (fun t => 2 * M.β * u t) (volume.restrict (Ioc 0 M.T)) := by
    refine Integrable.mono' (integrable_const (|2 * M.β| * M.Mtol))
      (hu.1.const_mul _) ?_
    filter_upwards [hu.2] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
  have hs := hu'.add ha
  refine ⟨Integrable.mono' (hs.abs.const_mul M.Mtol)
    ((hu'.1.add ha.1).mul (hv.1.sub hu.1)) ?_, Integrable.mono' (integrable_const (M.Mtol ^ 2))
    ((hu.1.sub hv.1).pow 2) ?_⟩
  · filter_upwards [hbd] with t ht
    rw [Real.norm_eq_abs, abs_mul, mul_comm M.Mtol]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  · filter_upwards [hbd] with t ht
    rw [Real.norm_eq_abs, abs_pow, abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2

/-- **Variational inequality for the infusion rate is the clipped-dose formula.** Let
`M_tol ≥ 0`, `β > 0`, `a` integrable on `(0, T]` and `I* ∈ U_ad`. Then
`∫₀ᵀ (2 β I*(t) + a(t)) (v(t) - I*(t)) dt ≥ 0` for every `v ∈ U_ad` if and only if
`I*(t) = max(0, min(M_tol, -a(t) / (2 β)))` for almost every `t ∈ [0, T]`. With
`a(t) = ∫_{ℝᴺ} ∂₁Γ(I*(t), d*(t, x)) r(t, x) dx` this is the passage from the necessary condition
(53) of the source's Theorem 4.2 to the characterization (59) of Corollary 4.1. -/
theorem variationalInequality_iff_doseProjection (hM : 0 ≤ M.Mtol) (hβ : 0 < M.β)
    {a I : ℝ → ℝ} (ha : IntegrableOn a (Ioc 0 M.T)) (hI : I ∈ M.admissibleControls) :
    (∀ v ∈ M.admissibleControls,
        0 ≤ ∫ t in Ioc 0 M.T, (2 * M.β * I t + a t) * (v t - I t)) ↔
      I =ᵐ[volume.restrict (Ioc 0 M.T)] fun t => doseProjection M.Mtol M.β (a t) := by
  set P : ℝ → ℝ := fun t => doseProjection M.Mtol M.β (a t) with hPdef
  have hcont : Continuous fun s => doseProjection M.Mtol M.β s := by
    unfold doseProjection
    fun_prop
  have hP : P ∈ M.admissibleControls :=
    ⟨hcont.comp_aestronglyMeasurable ha.aestronglyMeasurable,
      ae_of_all _ fun t => doseProjection_mem_Icc hM _ _⟩
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := M.integrable_of_admissible ha hI hP
    have hle : ∀ᵐ t ∂volume.restrict (Ioc 0 M.T),
        (2 * M.β * I t + a t) * (P t - I t) ≤ -(2 * M.β) * (I t - P t) ^ 2 := by
      filter_upwards [hI.2] with t ht
      have := doseProjection_variationalInequality hM hβ (a t) ht
      simp only [hPdef] at this ⊢
      nlinarith [this]
    have hmono := integral_mono_ae h₁ (h₂.const_mul (-(2 * M.β))) hle
    rw [integral_const_mul] at hmono
    have hnn : 0 ≤ ∫ t in Ioc 0 M.T, (I t - P t) ^ 2 :=
      integral_nonneg fun t => sq_nonneg _
    have hzero : ∫ t in Ioc 0 M.T, (I t - P t) ^ 2 = 0 := by
      nlinarith [h P hP]
    have hae := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) h₂).1 hzero
    filter_upwards [hae] with t ht
    simpa [sub_eq_zero] using ht
  · intro h v hv
    have hcongr : (fun t => (2 * M.β * I t + a t) * (v t - I t)) =ᵐ[volume.restrict (Ioc 0 M.T)]
        fun t => (2 * M.β * P t + a t) * (v t - P t) := by
      filter_upwards [h] with t ht
      rw [ht]
    rw [integral_congr_ae hcongr]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hv.2] with t ht
    exact doseProjection_variationalInequality hM hβ (a t) ht

end Model

end Domains.Biology.CancerGenomics.NonlocalChemotherapy
