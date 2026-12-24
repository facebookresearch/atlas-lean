/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.PlanarShooting.LogisticProfile
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Spatial invasion and dispersal ecology

Formal target statements for seven theorems on reaction–diffusion models of spatial ecology and
population genetics:

1. **Skellam–Kierstead–Slobodkin critical patch size (1951, 1953):** on a bounded connected `C²`
   habitat with hostile (Dirichlet) boundary, the diffusive logistic equation
   `∂ₜu = D Δu + r u (1 - u / K)` drives every solution to `0` when `r / D ≤ λ₁`, the principal
   Dirichlet eigenvalue of `-Δ`, and otherwise has a unique positive steady state attracting every
   nontrivial nonnegative solution; on `(0, L)`, `λ₁ = (π / L)²`, so persistence holds exactly
   when `L > π √(D / r)`.
2. **Dockery–Hutson–Mischaikow–Pernarowski evolution of slow dispersal (1998):** two competitors
   that differ only in their diffusion rates `d₁ < d₂` in a non-constant environment `m` with
   `∫ m > 0` and zero-flux boundary: the slower diffuser drives the faster one to extinction, and
   the principal Neumann eigenvalue of `-d Δ - m` is strictly increasing in `d`.
3. **Speirs–Gurney and Pachepsky–Lutscher–Nisbet–Lewis drift paradox (2001, 2005):** a logistic
   population in a river of length `L` with diffusion `D`, drift `v > 0`, a zero-flux upstream end
   and a hostile downstream end persists exactly when `v < 2 √(r D)` and `L` exceeds
   `L_c = 2 D / √(4 r D - v²) · (π - arctan (√(4 r D - v²) / v))`.
4. **Shigesada–Kawasaki–Teramoto cross-diffusion and the Lou–Ni theorems (1979, 1996):** for the
   SKT competition system with weak competition on an interval with zero-flux boundary, weak
   self- and cross-diffusion relative to diffusion allow only the constant coexistence steady
   state, while a large cross-diffusion pressure `ρ₁₂` creates non-constant positive steady states.
5. **Bramson's logarithmic correction (1978, 1983):** for `∂ₜu = ∂ₓₓu + u (1 - u)` with initial
   data vanishing on a right half-line and positive at `-∞`, the front sits at
   `2 t - (3 / 2) log t + C + o(1)` and the solution converges to a front of speed `2` in that
   frame, uniformly in space.
6. **Fife–McLeod stability of bistable fronts (1977):** for a bistable `f`, the front of
   `∂ₜu = ∂ₓₓu + f(u)` is unique up to translation, its speed has the sign of `∫₀¹ f`, and it
   attracts every initial datum lying above the middle zero `α` near `-∞` and below `α` near
   `+∞`, exponentially fast and up to a shift.
7. **Aronson–Weinberger hair-trigger effect and spreading speed (1975, 1978):** for
   `∂ₜu = Δu + f(u)` on `ℝᵈ`, every nontrivial perturbation of `0` invades when `f > 0` on
   `(0, 1)` and `f(s) ≥ κ s^(1 + 2 / d)` near `0`, and compactly supported disturbances spread with
   the minimal one-dimensional front speed `c*`, in the monostable case and, for data large on a
   large ball, in the bistable case with `∫₀¹ f > 0`.

Bounded domains of class `C²` are described by local defining functions (`IsBoundedC2Domain`)
and the zero-flux condition by the normal component of the gradient (`HasZeroNormalDerivative`).
The principal eigenvalues (by the Rayleigh principle), the critical river length and the minimal
front speed are written in place, as `let` bindings, in the statements that use them. Each
theorem about an evolution problem asserts that a solution in the stated class exists and
describes every such solution.

## References

- J. G. Skellam, *Random dispersal in theoretical populations*, Biometrika 38 (1951), 196–218.
- H. Kierstead and L. B. Slobodkin, *The size of water masses containing plankton blooms*,
  J. Mar. Res. 12 (1953), 141–147.
- R. S. Cantrell and C. Cosner, *Spatial Ecology via Reaction-Diffusion Equations*, Wiley,
  Chichester, 2003, Chapters 3 and 5.
- J. Shi, *Nonlinear reaction diffusion equations*, Chapter 4 of lecture notes for Math 490,
  College of William & Mary, 2004.
- J. Shi and R. Shivaji, *Persistence in reaction diffusion models with weak Allee effect*,
  J. Math. Biol. (2006), doi:10.1007/s00285-006-0373-7.
- J. Dockery, V. Hutson, K. Mischaikow and M. Pernarowski, *The evolution of slow dispersal rates:
  a reaction diffusion model*, J. Math. Biol. 37 (1998), 61–83.
- K.-Y. Lam and Y. Lou, *Persistence, competition, and evolution*, Chapter 8 of A. Bianchi et al.
  (eds.), *The Dynamics of Biological Systems*, Springer, 2019, doi:10.1007/978-3-030-22583-4_8.
- R. S. Cantrell and K.-Y. Lam, *On the evolution of slow dispersal in multi-species communities*,
  arXiv:2008.08498v1, 2020.
- D. C. Speirs and W. S. C. Gurney, *Population persistence in rivers and estuaries*, Ecology 82
  (2001), 1219–1237.
- E. Pachepsky, F. Lutscher, R. M. Nisbet and M. A. Lewis, *Persistence, spread and the drift
  paradox*, Theor. Popul. Biol. 67 (2005), 61–73.
- B. Xu and N. Liu, *Optimal diffusion rate of species in flowing habitat*, Adv. Difference Equ.
  (2017), doi:10.1186/s13662-017-1326-8.
- N. Shigesada, K. Kawasaki and E. Teramoto, *Spatial segregation of interacting species*,
  J. Theor. Biol. 79 (1979), 83–99.
- Y. Lou and W.-M. Ni, *Diffusion, self-diffusion and cross-diffusion*, J. Differential Equations
  131 (1996), 79–131.
- M. Bramson, *Maximal displacement of branching Brownian motion*, Comm. Pure Appl. Math. 31
  (1978), 531–581.
- M. Bramson, *Convergence of solutions of the Kolmogorov equation to travelling waves*, Mem.
  Amer. Math. Soc. 44 (1983), no. 285.
- F. Hamel, J. Nolen, J.-M. Roquejoffre and L. Ryzhik, *A short proof of the logarithmic Bramson
  correction in Fisher-KPP equations*, Netw. Heterog. Media 8 (2013), 275–289.
- J. Nolen, J.-M. Roquejoffre and L. Ryzhik, *Convergence to a single wave in the Fisher-KPP
  equation*, Chin. Ann. Math. Ser. B 38 (2017), 629–646.
- P. C. Fife and J. B. McLeod, *The approach of solutions of nonlinear diffusion equations to
  travelling front solutions*, Arch. Ration. Mech. Anal. 65 (1977), 335–361.
- D. G. Aronson and H. F. Weinberger, *Nonlinear diffusion in population genetics, combustion,
  and nerve pulse propagation*, in *Partial Differential Equations and Related Topics*, Lecture
  Notes in Math. 446, Springer, Berlin, 1975, 5–49.
- D. G. Aronson and H. F. Weinberger, *Multidimensional nonlinear diffusion arising in population
  genetics*, Adv. Math. 30 (1978), 33–76.
- M. Alfaro, *Fujita blow up phenomena and hair trigger effect: the role of dispersal tails*,
  arXiv:1605.00891v1, 2016.
- J. Lebl, *Tasty Bits of Several Complex Variables*, version 4.5.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace WantedExt.Biology.SpatialInvasionDispersalEcologyWanted

/-! ## Bounded `C²` domains and the zero-flux boundary condition -/

/-- **Local defining function of class $C^2$.**

Let $E$ be a finite-dimensional real inner product space, let $\Omega \subseteq E$ and let
$p \in E$. A function $\psi : E \to \mathbb{R}$ is a local defining function of class $C^2$ for
$\Omega$ at $p$ when $\psi$ is of class $C^2$ on $E$, its gradient $\nabla\psi(p)$ at $p$ is
nonzero, and there is a neighborhood $U$ of $p$ such that
$\Omega \cap U = \{x \in U : \psi(x) < 0\}$.

Source: defined here. -/
def IsLocalDefiningFunction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (p : E) (ψ : E → ℝ) : Prop :=
  ContDiff ℝ 2 ψ ∧ gradient ψ p ≠ 0 ∧ ∃ U ∈ 𝓝 p, Ω ∩ U = {x | ψ x < 0} ∩ U

/-- **Bounded domain of class $C^2$.**

Let $E$ be a finite-dimensional real inner product space and let $\Omega \subseteq E$. The set
$\Omega$ is a bounded domain of class $C^2$ when it is open, bounded, nonempty and connected, and
at every point $p$ of its boundary $\partial\Omega$ there are a function $\psi : E \to \mathbb{R}$
of class $C^2$ with nonzero gradient $\nabla\psi(p)$ and a neighborhood $U$ of $p$ such that
$\Omega \cap U = \{x \in U : \psi(x) < 0\}$.

Source: defined here, through local defining functions, with boundedness, nonemptiness and
connectedness added. Open subsets of $\mathbb{R}^n$ with boundary of class $C^k$ are defined
through local defining functions, negative exactly on the side of the set, in J. Lebl, *Tasty
Bits of Several Complex Variables*, version 4.5, Definition 2.2.1, p. 54; the class here is
$k = 2$. -/
def IsBoundedC2Domain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∀ p ∈ frontier Ω, ∃ ψ : E → ℝ, IsLocalDefiningFunction Ω p ψ

/-- **Zero-flux (homogeneous Neumann) boundary condition.**

Let $E$ be a finite-dimensional real inner product space, let $\Omega \subseteq E$ and let
$w : E \to \mathbb{R}$. The function $w$ satisfies the zero-flux condition
$\partial w / \partial \nu = 0$ on the boundary $\partial\Omega$ when the following holds for
every point $p \in \partial\Omega$ and every function $\psi : E \to \mathbb{R}$ of class $C^2$
with nonzero gradient $\nabla\psi(p)$ for which some neighborhood $U$ of $p$ satisfies
$\Omega \cap U = \{x \in U : \psi(x) < 0\}$: the inner product
$\langle \nabla w(x), \nabla\psi(p) \rangle$ tends to $0$ as $x$ tends to $p$ within $\Omega$.
At a point where $w$ is not differentiable, its gradient $\nabla w(x)$ is taken to be $0$.

Source: defined here, through local defining functions. The homogeneous Neumann condition
$\partial w / \partial \nu = 0$ on $\partial\Omega$, with $\nu$ the outward unit normal, is the
boundary condition of the system (1.1), p. 79, of Y. Lou and W.-M. Ni, *Diffusion, self-diffusion
and cross-diffusion*, J. Differential Equations 131 (1996), 79–131, who name it on p. 82. -/
def HasZeroNormalDerivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ p ∈ frontier Ω, ∀ ψ : E → ℝ, IsLocalDefiningFunction Ω p ψ →
    Tendsto (fun x => inner ℝ (gradient w x) (gradient ψ p)) (𝓝[Ω] p) (𝓝 0)

/-! ## Skellam and Kierstead–Slobodkin critical patch size -/

/-- **Classical solution of the diffusive logistic equation with hostile boundary.**

Let $E$ be a finite-dimensional real inner product space, let $\Omega \subseteq E$ with closure
$\bar\Omega$ and boundary $\partial\Omega$, let $D, r, K$ be real numbers and let
$u_0 : E \to \mathbb{R}$. A function $u : \mathbb{R} \times E \to \mathbb{R}$, written $u(t, x)$,
is a classical solution of the problem $\partial_t u = D\Delta u + ru(1 - u/K)$ in $\Omega$,
$u = 0$ on $\partial\Omega$, $u(0, \cdot) = u_0$, when:
1. $u$ is continuous on $[0, \infty) \times \bar\Omega$;
2. $u(0, x) = u_0(x)$ for every $x \in \bar\Omega$;
3. $u(t, x) = 0$ for every $t \ge 0$ and every $x \in \partial\Omega$;
4. for every $t > 0$ and every $x \in \Omega$, the function $u(t, \cdot)$ is of class $C^2$ near
   $x$, and $s \mapsto u(s, x)$ has derivative
   $D\Delta u(t, \cdot)(x) + ru(t, x)(1 - u(t, x)/K)$ at $s = t$, where $\Delta$ is the
   Laplacian in the space variable.

Source: defined here. The equation is the diffusive logistic model: J. G. Skellam, *Random
dispersal in theoretical populations*, Biometrika 38 (1951), 196–218, writes it in one space
dimension, with the density scaled so that the limiting level is $1$, as (14) in Section 3.4,
p. 203; J. Shi and R. Shivaji, *Persistence in reaction diffusion models with weak Allee effect*,
J. Math. Biol. (2006), doi:10.1007/s00285-006-0373-7, Section 1, pose the problem
$\partial_t u = D\Delta u + uf(x, u)$ on a bounded habitat with $u = 0$ on the boundary as (1.2),
of which this is the case $f = r(1 - u/K)$; see also R. S. Cantrell and C. Cosner, *Spatial
Ecology via Reaction-Diffusion Equations*, Wiley, Chichester, 2003, Chapter 3 (not read;
unverified). -/
structure IsDirichletLogisticSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (D r K : ℝ) (u₀ : E → ℝ) (u : ℝ → E → ℝ) : Prop where
  continuousOn : ContinuousOn (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ closure Ω)
  initial : ∀ x ∈ closure Ω, u 0 x = u₀ x
  boundary : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ frontier Ω, u t x = 0
  contDiffAt : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ContDiffAt ℝ 2 (u t) x
  equation : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω,
    HasDerivAt (fun s => u s x)
      (D * Laplacian.laplacian (u t) x + r * u t x * (1 - u t x / K)) t

/-- **Positive classical steady state of the diffusive logistic equation with hostile
boundary.**

Let $E$ be a finite-dimensional real inner product space, let $\Omega \subseteq E$ with closure
$\bar\Omega$ and boundary $\partial\Omega$, and let $D, r, K$ be real numbers. A function
$w : E \to \mathbb{R}$ is a positive classical steady state of
$\partial_t u = D\Delta u + ru(1 - u/K)$ in $\Omega$ with $u = 0$ on $\partial\Omega$ when $w$ is
continuous on $\bar\Omega$, $w = 0$ on $\partial\Omega$, $w > 0$ in $\Omega$, $w$ is of class
$C^2$ near every point of $\Omega$, and $D\Delta w + rw(1 - w/K) = 0$ in $\Omega$, where $\Delta$
is the Laplacian.

Source: defined here. The equation is the diffusive logistic model: J. G. Skellam, *Random
dispersal in theoretical populations*, Biometrika 38 (1951), 196–218, writes it in one space
dimension, with the density scaled so that the limiting level is $1$, as (14) in Section 3.4,
p. 203; J. Shi and R. Shivaji, *Persistence in reaction diffusion models with weak Allee effect*,
J. Math. Biol. (2006), doi:10.1007/s00285-006-0373-7, Section 1, pose the problem
$\partial_t u = D\Delta u + uf(x, u)$ on a bounded habitat with $u = 0$ on the boundary as (1.2),
of which this is the case $f = r(1 - u/K)$; see also R. S. Cantrell and C. Cosner, *Spatial
Ecology via Reaction-Diffusion Equations*, Wiley, Chichester, 2003, Chapter 3 (not read;
unverified). -/
structure IsDirichletLogisticSteadyState {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (D r K : ℝ) (w : E → ℝ) :
    Prop where
  continuousOn : ContinuousOn w (closure Ω)
  boundary : ∀ x ∈ frontier Ω, w x = 0
  pos : ∀ x ∈ Ω, 0 < w x
  contDiffAt : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x
  equation : ∀ x ∈ Ω, D * Laplacian.laplacian w x + r * w x * (1 - w x / K) = 0

/-- **Skellam–Kierstead–Slobodkin critical patch theorem, as a statement to prove.**

Let $\Omega$ be a nonempty bounded connected open set of class $C^2$ in a finite-dimensional real
inner product space (near each point $p$ of its boundary $\partial\Omega$, the set $\Omega$
coincides with the set where some $C^2$ function with nonzero gradient at $p$ is negative), let
$D, r, K > 0$, let $\lambda_1$ be the principal Dirichlet eigenvalue of $-\Delta$ on $\Omega$ (the
infimum of $\int |\nabla\varphi|^2 / \int \varphi^2$, integrals over the whole space for Lebesgue
measure, over nonzero $C^1$ functions $\varphi$ with compact support in $\Omega$), and let $u_0$
be continuous and nonnegative on the closure $\bar\Omega$, zero on $\partial\Omega$ and not
identically zero in $\Omega$. Consider $\partial_t u = D\Delta u + ru(1 - u/K)$ in $\Omega$ with
$u = 0$ on $\partial\Omega$ and $u(0, \cdot) = u_0$, with classical solutions continuous on
$[0, \infty) \times \bar\Omega$ and $C^2$ in space for $t > 0$, and positive steady states
(solutions of $D\Delta w + rw(1 - w/K) = 0$ in $\Omega$) continuous on $\bar\Omega$, zero on
$\partial\Omega$, positive and $C^2$ in $\Omega$. Then:
1. a classical solution exists;
2. a positive steady state exists if and only if $\lambda_1 < r/D$;
3. if $r/D \le \lambda_1$, every solution tends to $0$ uniformly on $\bar\Omega$;
4. if $\lambda_1 < r/D$, there is a positive steady state $u^*$, every positive steady state
   equals $u^*$ on $\bar\Omega$, and every solution tends to $u^*$ uniformly on $\bar\Omega$.

Source: J. Shi and R. Shivaji, *Persistence in reaction diffusion models with weak Allee effect*,
J. Math. Biol. (2006), doi:10.1007/s00285-006-0373-7, Theorem 2 in Section 2 for clauses 2 and 4,
with convergence in $H^1_0(\Omega)$, and Section 1 for the extinction of clause 3 when
$r/D < \lambda_1$; J. Shi, *Nonlinear reaction diffusion equations*, Chapter 4 of lecture notes
for Math 490, College of William & Mary, 2004, Theorem 4.6, pp. 64–65, for the dichotomy on an
interval; J. G. Skellam, *Random dispersal in theoretical populations*, Biometrika 38 (1951),
196–218, Section 3.3, case (iii), p. 203, for the critical size of an interval habitat with
hostile ends; R. S. Cantrell and C. Cosner, *Spatial Ecology via Reaction-Diffusion Equations*,
Wiley, Chichester, 2003, Chapter 3 (not read; unverified). Shi and Shivaji credit Theorem 2 to
earlier work, Cantrell and Cosner's included, and omit its proof. The sources do not prove the
existence clause, the borderline case $r/D = \lambda_1$ of clause 3, or the uniform convergence on
$\bar\Omega$, in this exact classical-solution formulation, on an arbitrary bounded domain of
class $C^2$ in any finite dimension. -/
theorem_wanted skellam_critical_patch_dichotomy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) (hΩ : IsBoundedC2Domain Ω) (D r K : ℝ) (hD : 0 < D) (hr : 0 < r) (hK : 0 < K)
    (u₀ : E → ℝ) (hu₀ : ContinuousOn u₀ (closure Ω)) (hu₀_nonneg : ∀ x ∈ closure Ω, 0 ≤ u₀ x)
    (hu₀_bdry : ∀ x ∈ frontier Ω, u₀ x = 0) (hu₀_ne : ∃ x ∈ Ω, u₀ x ≠ 0) :
    let lam₁ : ℝ := sInf {q : ℝ | ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Ω ∧ φ ≠ 0 ∧ q = (∫ x, ‖gradient φ x‖ ^ 2) / ∫ x, φ x ^ 2}
    (∃ u, IsDirichletLogisticSolution Ω D r K u₀ u) ∧
    ((∃ w, IsDirichletLogisticSteadyState Ω D r K w) ↔ lam₁ < r / D) ∧
    (r / D ≤ lam₁ →
      ∀ u, IsDirichletLogisticSolution Ω D r K u₀ u →
        TendstoUniformlyOn u (fun _ => 0) atTop (closure Ω)) ∧
    (lam₁ < r / D →
      ∃ uStar, IsDirichletLogisticSteadyState Ω D r K uStar ∧
        (∀ w, IsDirichletLogisticSteadyState Ω D r K w → Set.EqOn w uStar (closure Ω)) ∧
        ∀ u, IsDirichletLogisticSolution Ω D r K u₀ u →
          TendstoUniformlyOn u uStar atTop (closure Ω))

/-- **Critical patch length on an interval, as a statement to prove.**

Let $L, D, r > 0$, and let $\lambda_1$ be the principal Dirichlet eigenvalue of $-d^2/dx^2$ on the
interval $(0, L)$: the infimum of $\int_{\mathbb{R}} \varphi'(x)^2 \, dx / \int_{\mathbb{R}}
\varphi(x)^2 \, dx$ over the nonzero functions $\varphi : \mathbb{R} \to \mathbb{R}$ of class
$C^1$ whose support is compact and contained in $(0, L)$. Then:
1. the interval $(0, L)$ is a bounded domain of class $C^2$ in $\mathbb{R}$: it is open, bounded,
   nonempty and connected, and near each endpoint $p$ it coincides with the set where some $C^2$
   function with nonzero derivative at $p$ is negative;
2. $\lambda_1 = (\pi/L)^2$;
3. $\lambda_1 < r/D$ holds if and only if $L > \pi\sqrt{D/r}$, the critical patch length.

Source: J. Shi, *Nonlinear reaction diffusion equations*, Chapter 4 of lecture notes for Math 490,
College of William & Mary, 2004, pp. 51–52, for the critical patch size $\pi\sqrt{D/r}$ of the
diffusive logistic equation on an interval with hostile ends; J. G. Skellam, *Random dispersal in
theoretical populations*, Biometrika 38 (1951), 196–218, Section 3.3, case (iii), p. 203, for the
existence of a critical length of such an interval. The sources do not prove clause 1, nor the
eigenvalue identity of clause 2 for this exact class of test functions. -/
theorem_wanted skellam_critical_patch_length (L D r : ℝ) (hL : 0 < L) (hD : 0 < D) (hr : 0 < r) :
    let lam₁ : ℝ := sInf {q : ℝ | ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Set.Ioo 0 L ∧ φ ≠ 0 ∧ q = (∫ x, ‖gradient φ x‖ ^ 2) / ∫ x, φ x ^ 2}
    IsBoundedC2Domain (Set.Ioo (0 : ℝ) L) ∧
    lam₁ = (Real.pi / L) ^ 2 ∧
    (lam₁ < r / D ↔ Real.pi * Real.sqrt (D / r) < L)

/-! ## Dockery–Hutson–Mischaikow–Pernarowski evolution of slow dispersal -/

/-- **Positive classical steady state of the diffusive logistic equation with zero-flux
boundary.**

Let $E$ be a finite-dimensional real inner product space, let $\Omega \subseteq E$ with closure
$\bar\Omega$ and boundary $\partial\Omega$, let $d$ be a real number and let
$m : E \to \mathbb{R}$. A function $w : E \to \mathbb{R}$ is a positive classical steady state of
$d\Delta w + w(m - w) = 0$ in $\Omega$ with zero-flux boundary when:
1. $w$ is continuous and positive on $\bar\Omega$;
2. $w$ is of class $C^2$ near every point of $\Omega$ and $d\Delta w + w(m - w) = 0$ in $\Omega$,
   where $\Delta$ is the Laplacian;
3. for every $p \in \partial\Omega$ and every function $\psi : E \to \mathbb{R}$ of class $C^2$
   with nonzero gradient $\nabla\psi(p)$ for which some neighborhood $U$ of $p$ satisfies
   $\Omega \cap U = \{x \in U : \psi(x) < 0\}$, the inner product
   $\langle \nabla w(x), \nabla\psi(p) \rangle$ tends to $0$ as $x$ tends to $p$ within
   $\Omega$.

Source: defined here. The equation is the steady-state equation (1.3) of R. S. Cantrell and
K.-Y. Lam, *On the evolution of slow dispersal in multi-species communities*, arXiv:2008.08498v1,
2020, Section 1, whose unique positive solution they denote $\theta_d$; see also R. S. Cantrell and
C. Cosner, *Spatial Ecology via Reaction-Diffusion Equations*, Wiley, Chichester, 2003, Chapter 5
(not read; unverified). -/
structure IsNeumannLogisticSteadyState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (d : ℝ) (m w : E → ℝ) : Prop where
  continuousOn : ContinuousOn w (closure Ω)
  pos : ∀ x ∈ closure Ω, 0 < w x
  contDiffAt : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x
  equation : ∀ x ∈ Ω, d * Laplacian.laplacian w x + w x * (m x - w x) = 0
  neumann : HasZeroNormalDerivative Ω w

/-- **Classical solution of the competition system of a slow and a fast diffuser.**

Let $E$ be a finite-dimensional real inner product space, let $\Omega \subseteq E$ with closure
$\bar\Omega$ and boundary $\partial\Omega$, let $d_1, d_2$ be real numbers and let
$m, u_0, v_0 : E \to \mathbb{R}$. A pair of functions $u, v : \mathbb{R} \times E \to \mathbb{R}$
is a classical solution of the system $\partial_t u = d_1\Delta u + u(m - u - v)$,
$\partial_t v = d_2\Delta v + v(m - u - v)$ in $\Omega$ with zero-flux boundary and initial values
$u_0, v_0$ when:
1. $u$ and $v$ are continuous on $[0, \infty) \times \bar\Omega$;
2. $u(0, x) = u_0(x)$ and $v(0, x) = v_0(x)$ for every $x \in \bar\Omega$;
3. for every $t > 0$ and every $x \in \Omega$, the functions $u(t, \cdot)$ and $v(t, \cdot)$ are
   of class $C^2$ near $x$, and $s \mapsto u(s, x)$ and $s \mapsto v(s, x)$ have derivatives
   $d_1\Delta u(t, \cdot)(x) + u(t, x)(m(x) - u(t, x) - v(t, x))$ and
   $d_2\Delta v(t, \cdot)(x) + v(t, x)(m(x) - u(t, x) - v(t, x))$ at $s = t$, where $\Delta$ is
   the Laplacian in the space variable;
4. for every $t > 0$, both $w = u(t, \cdot)$ and $w = v(t, \cdot)$ satisfy the zero-flux
   condition: for every $p \in \partial\Omega$ and every function $\psi : E \to \mathbb{R}$ of
   class $C^2$ with nonzero gradient $\nabla\psi(p)$ for which some neighborhood $U$ of $p$
   satisfies $\Omega \cap U = \{x \in U : \psi(x) < 0\}$, the inner product
   $\langle \nabla w(x), \nabla\psi(p) \rangle$ tends to $0$ as $x$ tends to $p$ within
   $\Omega$.

Source: defined here. The system is (8.56) in Section 8.4 of K.-Y. Lam and Y. Lou, *Persistence,
competition, and evolution*, Chapter 8 of A. Bianchi et al. (eds.), *The Dynamics of Biological
Systems*, Springer, 2019, doi:10.1007/978-3-030-22583-4_8, and the two-species case of (1.1) in
Section 1 of R. S. Cantrell and K.-Y. Lam, *On the evolution of slow dispersal in multi-species
communities*, arXiv:2008.08498v1, 2020; both works credit its analysis to Dockery, Hutson,
Mischaikow and Pernarowski, Lam and Lou just before Theorem 8.12 and Cantrell and Lam in their
Theorem 1.1. -/
structure IsSlowFastCompetitionSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E) (d₁ d₂ : ℝ) (m u₀ v₀ : E → ℝ)
    (u v : ℝ → E → ℝ) : Prop where
  continuousOn_u : ContinuousOn (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ closure Ω)
  continuousOn_v : ContinuousOn (Function.uncurry v) (Set.Ici (0 : ℝ) ×ˢ closure Ω)
  initial : ∀ x ∈ closure Ω, u 0 x = u₀ x ∧ v 0 x = v₀ x
  contDiffAt : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω, ContDiffAt ℝ 2 (u t) x ∧ ContDiffAt ℝ 2 (v t) x
  equation_u : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω,
    HasDerivAt (fun s => u s x)
      (d₁ * Laplacian.laplacian (u t) x + u t x * (m x - u t x - v t x)) t
  equation_v : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω,
    HasDerivAt (fun s => v s x)
      (d₂ * Laplacian.laplacian (v t) x + v t x * (m x - u t x - v t x)) t
  neumann : ∀ t : ℝ, 0 < t → HasZeroNormalDerivative Ω (u t) ∧ HasZeroNormalDerivative Ω (v t)

/-- **Evolution of slow dispersal, as a statement to prove.**

Let $\Omega$ be a nonempty bounded connected open set of class $C^2$ in a finite-dimensional real
inner product space $E$, with closure $\bar\Omega$ and boundary $\partial\Omega$: near each
$p \in \partial\Omega$, the set $\Omega$ coincides with $\{\psi < 0\}$ for some function
$\psi : E \to \mathbb{R}$ of class $C^2$ with $\nabla\psi(p) \neq 0$; call such a $\psi$ a
defining function at $p$. A function $w$ satisfies the zero-flux condition when, for every
$p \in \partial\Omega$ and every defining function $\psi$ at $p$,
$\langle \nabla w(x), \nabla\psi(p) \rangle$ tends to $0$ as $x$ tends to $p$ within $\Omega$.
Let $m : E \to \mathbb{R}$ be of class $C^2$, non-constant on $\Omega$, with $\int_\Omega m > 0$,
and let $0 < d_1 < d_2$. For real $d$, let $\sigma_1(d)$ be the principal Neumann eigenvalue of
$-d\Delta - m$ on $\Omega$, the infimum of
$\bigl(d\int_\Omega |\nabla\varphi|^2 - \int_\Omega m\varphi^2\bigr) / \int_\Omega \varphi^2$ over
the functions $\varphi : E \to \mathbb{R}$ of class $C^1$ with $\int_\Omega \varphi^2 \neq 0$
(integrals for Lebesgue measure). Consider the competition system
$\partial_t u = d_1\Delta u + u(m - u - v)$, $\partial_t v = d_2\Delta v + v(m - u - v)$ in
$\Omega$ with zero-flux boundary and initial values $u_0, v_0$; its classical solutions are pairs
$u, v$ continuous on $[0, \infty) \times \bar\Omega$, equal to $u_0, v_0$ at time $0$ on
$\bar\Omega$, and, for $t > 0$, of class $C^2$ in space near every point of $\Omega$, satisfying
the two equations in $\Omega$ and the zero-flux condition. Then:
1. $\sigma_1$ is strictly increasing on $(0, \infty)$;
2. there is a function $u^*$, continuous and positive on $\bar\Omega$, of class $C^2$ near every
   point of $\Omega$, with $d_1\Delta u^* + u^*(m - u^*) = 0$ in $\Omega$ and the zero-flux
   condition, such that for all initial values $u_0, v_0$ continuous and nonnegative on
   $\bar\Omega$ with $u_0$ not identically zero in $\Omega$, the competition system has a
   classical solution, and every classical solution satisfies $u(t, \cdot) \to u^*$ and
   $v(t, \cdot) \to 0$ uniformly on $\bar\Omega$ as $t \to \infty$.

Source: K.-Y. Lam and Y. Lou, *Persistence, competition, and evolution*, Chapter 8 of A. Bianchi
et al. (eds.), *The Dynamics of Biological Systems*, Springer, 2019,
doi:10.1007/978-3-030-22583-4_8, Lemma 8.1 in Section 8.2 for clause 1 and Theorem 8.12 in
Section 8.4 for clause 2, which they credit to Dockery, Hutson, Mischaikow and Pernarowski;
R. S. Cantrell and K.-Y. Lam, *On the evolution of slow dispersal in multi-species communities*,
arXiv:2008.08498v1, 2020, Theorem 1.1, for clause 2, citing Lemmas 3.9 and 4.1 of J. Dockery,
V. Hutson, K. Mischaikow and M. Pernarowski, *The evolution of slow dispersal rates: a reaction
diffusion model*, J. Math. Biol. 37 (1998), 61–83 (not read; unverified); R. S. Cantrell and
C. Cosner, *Spatial Ecology via Reaction-Diffusion Equations*, Wiley, Chichester, 2003, Chapter 5
(not read; unverified). Lam and Lou state Lemma 8.1 with a reference instead of a proof, and both
read works take a domain with smooth boundary. The sources do not prove the existence and uniform
convergence clauses in this exact classical-solution formulation, on a domain of class $C^2$, with
the zero-flux condition stated through defining functions. -/
theorem_wanted dockery_slow_dispersal_wins {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) (hΩ : IsBoundedC2Domain Ω) (m : E → ℝ) (hm : ContDiff ℝ 2 m)
    (hm_nonconst : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y) (hm_int : 0 < ∫ x in Ω, m x)
    (d₁ d₂ : ℝ) (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) :
    let σ₁ : ℝ → ℝ := fun d => sInf {q : ℝ | ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧
      (∫ x in Ω, φ x ^ 2) ≠ 0 ∧
      q = (d * (∫ x in Ω, ‖gradient φ x‖ ^ 2) - ∫ x in Ω, m x * φ x ^ 2) / ∫ x in Ω, φ x ^ 2}
    StrictMonoOn σ₁ (Set.Ioi 0) ∧
    ∃ uStar, IsNeumannLogisticSteadyState Ω d₁ m uStar ∧
      ∀ u₀ v₀ : E → ℝ, ContinuousOn u₀ (closure Ω) → ContinuousOn v₀ (closure Ω) →
        (∀ x ∈ closure Ω, 0 ≤ u₀ x) → (∀ x ∈ closure Ω, 0 ≤ v₀ x) → (∃ x ∈ Ω, u₀ x ≠ 0) →
        (∃ u v, IsSlowFastCompetitionSolution Ω d₁ d₂ m u₀ v₀ u v) ∧
        ∀ u v, IsSlowFastCompetitionSolution Ω d₁ d₂ m u₀ v₀ u v →
          TendstoUniformlyOn u uStar atTop (closure Ω) ∧
          TendstoUniformlyOn v (fun _ => 0) atTop (closure Ω)

/-! ## The drift paradox: critical river length -/

/-- **Classical solution of the logistic advection–diffusion equation in a river.**

Let $L, D, v, r, K$ be real numbers and let $u_0 : \mathbb{R} \to \mathbb{R}$. A function
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, written $u(t, x)$, is a classical solution of
the river problem $\partial_t u = D\partial_{xx} u - v\partial_x u + ru(1 - u/K)$ on $(0, L)$, with
zero-flux upstream end $D\partial_x u - vu = 0$ at $x = 0$, hostile downstream end $u = 0$ at
$x = L$ and initial value $u_0$, when:
1. $u$ is continuous on $[0, \infty) \times [0, L]$;
2. $u(0, x) = u_0(x)$ for every $x \in [0, L]$;
3. for every $t > 0$ and every $x \in (0, L)$, the function $u(t, \cdot)$ is twice
   differentiable at $x$, and $s \mapsto u(s, x)$ has derivative
   $D\partial_{xx} u(t, x) - v\partial_x u(t, x) + ru(t, x)(1 - u(t, x)/K)$ at $s = t$;
4. for every $t > 0$, the function $u(t, \cdot)$ has a right derivative $a$ at $0$ (relative to
   $[0, L]$) with $Da - vu(t, 0) = 0$;
5. $u(t, L) = 0$ for every $t \ge 0$.

Source: defined here. The model is (1) with the boundary conditions (2), p. 62, of E. Pachepsky,
F. Lutscher, R. M. Nisbet and M. A. Lewis, *Persistence, spread and the drift paradox*, Theor.
Popul. Biol. 67 (2005), 61–73, with logistic per capita growth; on the same page they describe it
as the simplest model of Speirs and Gurney. With $K = r$ it is also
(1.1)–(1.2) of B. Xu and N. Liu, *Optimal diffusion rate of species in flowing habitat*, Adv.
Difference Equ. (2017), doi:10.1186/s13662-017-1326-8. -/
structure IsRiverSolution (L D v r K : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ Set.Icc 0 L)
  initial : ∀ x ∈ Set.Icc 0 L, u 0 x = u₀ x
  space : ∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo 0 L,
    HasDerivAt (u t) (deriv (u t) x) x ∧ HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x
  equation : ∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo 0 L,
    HasDerivAt (fun s => u s x)
      (D * deriv (deriv (u t)) x - v * deriv (u t) x + r * u t x * (1 - u t x / K)) t
  upstream : ∀ t : ℝ, 0 < t →
    ∃ a : ℝ, HasDerivWithinAt (u t) a (Set.Icc 0 L) 0 ∧ D * a - v * u t 0 = 0
  downstream : ∀ t : ℝ, 0 ≤ t → u t L = 0

/-- **Positive classical steady state of the logistic advection–diffusion equation in a
river.**

Let $L, D, v, r, K$ be real numbers. A function $w : \mathbb{R} \to \mathbb{R}$ is a positive
classical steady state of the river problem
$\partial_t u = D\partial_{xx} u - v\partial_x u + ru(1 - u/K)$ on $(0, L)$, with zero-flux
upstream end $D\partial_x u - vu = 0$ at $x = 0$ and hostile downstream end $u = 0$ at $x = L$,
when $w$ is continuous on $[0, L]$ and positive on $[0, L)$, $w$ is twice differentiable at every
point of $(0, L)$ with $Dw'' - vw' + rw(1 - w/K) = 0$ there, $w$ has a right derivative $a$ at $0$
(relative to $[0, L]$) with $Da - vw(0) = 0$, and $w(L) = 0$.

Source: defined here. The model is (1) with the boundary conditions (2), p. 62, of E. Pachepsky,
F. Lutscher, R. M. Nisbet and M. A. Lewis, *Persistence, spread and the drift paradox*, Theor.
Popul. Biol. 67 (2005), 61–73, with logistic per capita growth; on the same page they describe it
as the simplest model of Speirs and Gurney. With $K = r$ it is also
(1.1)–(1.2) of B. Xu and N. Liu, *Optimal diffusion rate of species in flowing habitat*, Adv.
Difference Equ. (2017), doi:10.1186/s13662-017-1326-8. -/
structure IsRiverSteadyState (L D v r K : ℝ) (w : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn w (Set.Icc 0 L)
  pos : ∀ x ∈ Set.Ico 0 L, 0 < w x
  space : ∀ x ∈ Set.Ioo 0 L,
    HasDerivAt w (deriv w x) x ∧ HasDerivAt (deriv w) (deriv (deriv w) x) x
  equation : ∀ x ∈ Set.Ioo 0 L,
    D * deriv (deriv w) x - v * deriv w x + r * w x * (1 - w x / K) = 0
  upstream : ∃ a : ℝ, HasDerivWithinAt w a (Set.Icc 0 L) 0 ∧ D * a - v * w 0 = 0
  downstream : w L = 0

/-- **Drift paradox and critical river length, as a statement to prove.**

Let $L, D, v, r, K > 0$ and let $u_0$ be continuous and nonnegative on $[0, L]$ with
$u_0(L) = 0$ and not identically zero on $[0, L]$. Consider the logistic advection–diffusion
problem in a river $[0, L]$: $\partial_t u = D\partial_{xx} u - v\partial_x u + ru(1 - u/K)$ on
$(0, L)$, with zero-flux upstream end $D\partial_x u - vu = 0$ at $x = 0$, hostile downstream end
$u = 0$ at $x = L$, and $u(0, \cdot) = u_0$. Its classical solutions are the functions $u(t, x)$
continuous on $[0, \infty) \times [0, L]$, equal to $u_0$ at time $0$, vanishing at $x = L$ for
$t \ge 0$, and, for $t > 0$, twice differentiable in $x$ on $(0, L)$ with the equation holding
there and with a right derivative $a$ in $x$ at $x = 0$ satisfying $Da - vu(t, 0) = 0$. Its
positive steady states are the functions $w$ continuous on $[0, L]$, positive on $[0, L)$, twice
differentiable on $(0, L)$ with $Dw'' - vw' + rw(1 - w/K) = 0$ there, with a right derivative $a$
at $0$ satisfying $Da - vw(0) = 0$, and with $w(L) = 0$. Let
$L_c = \frac{2D}{\sqrt{4rD - v^2}}\bigl(\pi - \arctan\frac{\sqrt{4rD - v^2}}{v}\bigr)$, and say
that the population persists when $v < 2\sqrt{rD}$ and $L_c < L$. Then:
1. a classical solution exists;
2. a positive steady state exists if and only if the population persists; in particular, when
   $v \ge 2\sqrt{rD}$ there is no positive steady state, whatever the length $L$;
3. if the population does not persist, every classical solution tends to $0$ uniformly on
   $[0, L]$ as $t \to \infty$;
4. if the population persists, there is a positive steady state $w$, every positive steady state
   equals $w$ on $[0, L]$, and every classical solution tends to $w$ uniformly on $[0, L]$ as
   $t \to \infty$.

Source: B. Xu and N. Liu, *Optimal diffusion rate of species in flowing habitat*, Adv. Difference
Equ. (2017), doi:10.1186/s13662-017-1326-8, Section 2, the display of the critical length $L^*$
just before (2.2) and (2.2) itself, for the critical length $L_c$ and the persistence criterion;
E. Pachepsky, F. Lutscher, R. M. Nisbet and M. A. Lewis, *Persistence, spread and the drift
paradox*, Theor. Popul. Biol. 67 (2005), 61–73, (21), p. 67, for the washout threshold
$v = 2\sqrt{rD}$; R. S. Cantrell and C. Cosner, *Spatial Ecology via Reaction-Diffusion
Equations*, Wiley, Chichester, 2003, Chapter 3 (not read; unverified), for the logistic
dichotomy. Both read works credit the critical length and the threshold to Speirs and Gurney and
do not prove them, and they phrase the criterion as persistence, not as the existence of a positive
steady state. The sources do not prove the existence, uniqueness and uniform convergence clauses in
this exact classical-solution formulation. -/
theorem_wanted drift_paradox_critical_river_length (L D v r K : ℝ) (hL : 0 < L) (hD : 0 < D)
    (hv : 0 < v) (hr : 0 < r) (hK : 0 < K) (u₀ : ℝ → ℝ) (hu₀ : ContinuousOn u₀ (Set.Icc 0 L))
    (hu₀_nonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ u₀ x) (hu₀_L : u₀ L = 0)
    (hu₀_ne : ∃ x ∈ Set.Icc 0 L, u₀ x ≠ 0) :
    let Lc : ℝ := 2 * D / Real.sqrt (4 * r * D - v ^ 2) *
      (Real.pi - Real.arctan (Real.sqrt (4 * r * D - v ^ 2) / v))
    let persists : Prop := v < 2 * Real.sqrt (r * D) ∧ Lc < L
    (∃ u, IsRiverSolution L D v r K u₀ u) ∧
    ((∃ w, IsRiverSteadyState L D v r K w) ↔ persists) ∧
    (¬ persists → ∀ u, IsRiverSolution L D v r K u₀ u →
      TendstoUniformlyOn u (fun _ => 0) atTop (Set.Icc 0 L)) ∧
    (persists → ∃ w, IsRiverSteadyState L D v r K w ∧
      (∀ w', IsRiverSteadyState L D v r K w' → Set.EqOn w' w (Set.Icc 0 L)) ∧
      ∀ u, IsRiverSolution L D v r K u₀ u → TendstoUniformlyOn u w atTop (Set.Icc 0 L))

/-! ## Shigesada–Kawasaki–Teramoto cross-diffusion: the Lou–Ni theorems -/

/-- **Positive classical steady state of the Shigesada–Kawasaki–Teramoto competition system.**

Let $L$, $d_1, d_2$, $\rho_{11}, \rho_{12}, \rho_{21}, \rho_{22}$ and
$a_1, a_2, b_1, b_2, c_1, c_2$ be real numbers. A pair of functions
$u, v : \mathbb{R} \to \mathbb{R}$ is a positive classical steady state of the
Shigesada–Kawasaki–Teramoto competition system on $[0, L]$ with zero-flux boundary when:
1. $u$ and $v$ are of class $C^2$ on $[0, L]$ and positive on $[0, L]$;
2. $u$ and $v$ have one-sided derivative $0$ (relative to $[0, L]$) at $0$ and at $L$;
3. for every $x \in (0, L)$,
   $((d_1 + \rho_{11}u + \rho_{12}v)u)''(x) + u(x)(a_1 - b_1u(x) - c_1v(x)) = 0$ and
   $((d_2 + \rho_{21}u + \rho_{22}v)v)''(x) + v(x)(a_2 - b_2u(x) - c_2v(x)) = 0$, where a prime
   denotes the derivative in $x$.

Source: defined here, in one space dimension. The system is the steady-state problem (1.3), p. 81,
of Y. Lou and W.-M. Ni, *Diffusion, self-diffusion and cross-diffusion*, J. Differential Equations
131 (1996), 79–131, on the interval $(0, L)$; on p. 79 they attribute the time-dependent system
(1.1) to Shigesada, Kawasaki and Teramoto. -/
structure IsSKTSteadyState (L d₁ d₂ ρ₁₁ ρ₁₂ ρ₂₁ ρ₂₂ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (u v : ℝ → ℝ) :
    Prop where
  contDiffOn : ContDiffOn ℝ 2 u (Set.Icc 0 L) ∧ ContDiffOn ℝ 2 v (Set.Icc 0 L)
  pos : ∀ x ∈ Set.Icc 0 L, 0 < u x ∧ 0 < v x
  neumann : HasDerivWithinAt u 0 (Set.Icc 0 L) 0 ∧ HasDerivWithinAt u 0 (Set.Icc 0 L) L ∧
    HasDerivWithinAt v 0 (Set.Icc 0 L) 0 ∧ HasDerivWithinAt v 0 (Set.Icc 0 L) L
  equation : ∀ x ∈ Set.Ioo 0 L,
    deriv (deriv (fun y => (d₁ + ρ₁₁ * u y + ρ₁₂ * v y) * u y)) x +
        u x * (a₁ - b₁ * u x - c₁ * v x) = 0 ∧
      deriv (deriv (fun y => (d₂ + ρ₂₁ * u y + ρ₂₂ * v y) * v y)) x +
        v x * (a₂ - b₂ * u x - c₂ * v x) = 0

/-- **Lou–Ni theorems for the Shigesada–Kawasaki–Teramoto cross-diffusion system, as a statement
to prove.**

Let $L > 0$ and let $a_1, a_2, b_1, b_2, c_1, c_2 > 0$ satisfy the weak competition condition
$c_1/c_2 < a_1/a_2 < b_1/b_2$. For real $d_1, d_2$ and
$\rho_{11}, \rho_{12}, \rho_{21}, \rho_{22}$, a steady state is a pair of functions $u, v$ that
are of class $C^2$ and positive on $[0, L]$, have one-sided derivative $0$ at both ends of
$[0, L]$, and satisfy, on $(0, L)$,
$((d_1 + \rho_{11}u + \rho_{12}v)u)'' + u(a_1 - b_1u - c_1v) = 0$ and
$((d_2 + \rho_{21}u + \rho_{22}v)v)'' + v(a_2 - b_2u - c_2v) = 0$, where a prime denotes the
derivative in $x$. Let $u^* = (a_1c_2 - a_2c_1)/(b_1c_2 - b_2c_1)$ and
$v^* = (b_1a_2 - b_2a_1)/(b_1c_2 - b_2c_1)$. Then:
1. $u^* > 0$ and $v^* > 0$;
2. (weak self- and cross-diffusion) there is $C_3 > 0$ such that, for all $d_1, d_2 > 0$ and
   $\rho_{11}, \rho_{12}, \rho_{21}, \rho_{22} \ge 0$ with $\rho_{11}/d_1$, $\rho_{12}/d_1$,
   $\rho_{21}/d_2$, $\rho_{22}/d_2 \le C_3$, every steady state equals the constant pair
   $(u^*, v^*)$ on $[0, L]$; in particular this holds without self- and cross-diffusion, when all
   $\rho_{ij}$ vanish;
3. (strong cross-diffusion creates patterns) if $a_1/a_2 > (b_1/b_2 + c_1/c_2)/2$, then for every
   odd positive integer $k$ and all $d_1, d_2 > 0$ and $\rho_{11}, \rho_{21}, \rho_{22} \ge 0$ with
   $(b_2u^* - c_2v^*)/((k + 1)\pi/L)^2 < d_2 + 2v^*\rho_{22} < (b_2u^* - c_2v^*)/(k\pi/L)^2$, there
   is a real number $\Lambda$ such that for every $\rho_{12} \ge \Lambda$ there is a steady state
   $(u, v)$ that is not constant on $[0, L]$.

On an interval the nonzero Neumann eigenvalues $(k\pi/L)^2$, $k \ge 1$, of $-d^2/dx^2$ are all
simple, so the parity hypothesis that Lou and Ni use in Theorem 5.9 (p. 114) and in the proof of
their Theorem 1.3 (p. 115), that the multiplicities of the first $k$ nonzero eigenvalues add up to
an odd number, says exactly that $k$ is odd.

Source: Y. Lou and W.-M. Ni, *Diffusion, self-diffusion and cross-diffusion*, J. Differential
Equations 131 (1996), 79–131, Theorem 1.2(i), p. 82, for clause 2, and Theorem 1.3(i), p. 82,
with Theorem 5.9, p. 114, and the proof of Theorem 1.3, p. 115, for clause 3; their steady-state
system is (1.3), p. 81, and on p. 79 they attribute the time-dependent system (1.1) to Shigesada,
Kawasaki and Teramoto. The sources do not prove clause
1, which is elementary algebra, nor the restatement of the parity hypothesis for an interval. -/
theorem_wanted lou_ni_cross_diffusion_steady_states (L a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (hL : 0 < L)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hweak₁ : c₁ / c₂ < a₁ / a₂) (hweak₂ : a₁ / a₂ < b₁ / b₂) :
    let uStar := (a₁ * c₂ - a₂ * c₁) / (b₁ * c₂ - b₂ * c₁)
    let vStar := (b₁ * a₂ - b₂ * a₁) / (b₁ * c₂ - b₂ * c₁)
    0 < uStar ∧ 0 < vStar ∧
    (∃ C₃ : ℝ, 0 < C₃ ∧ ∀ d₁ d₂ ρ₁₁ ρ₁₂ ρ₂₁ ρ₂₂ : ℝ, 0 < d₁ → 0 < d₂ →
      0 ≤ ρ₁₁ → 0 ≤ ρ₁₂ → 0 ≤ ρ₂₁ → 0 ≤ ρ₂₂ →
      ρ₁₁ / d₁ ≤ C₃ → ρ₁₂ / d₁ ≤ C₃ → ρ₂₁ / d₂ ≤ C₃ → ρ₂₂ / d₂ ≤ C₃ →
      ∀ u v : ℝ → ℝ, IsSKTSteadyState L d₁ d₂ ρ₁₁ ρ₁₂ ρ₂₁ ρ₂₂ a₁ a₂ b₁ b₂ c₁ c₂ u v →
        ∀ x ∈ Set.Icc 0 L, u x = uStar ∧ v x = vStar) ∧
    ((b₁ / b₂ + c₁ / c₂) / 2 < a₁ / a₂ →
      ∀ k : ℕ, Odd k → ∀ d₁ d₂ ρ₁₁ ρ₂₁ ρ₂₂ : ℝ, 0 < d₁ → 0 < d₂ →
        0 ≤ ρ₁₁ → 0 ≤ ρ₂₁ → 0 ≤ ρ₂₂ →
        (b₂ * uStar - c₂ * vStar) / (((k : ℝ) + 1) * Real.pi / L) ^ 2 <
          d₂ + 2 * vStar * ρ₂₂ →
        d₂ + 2 * vStar * ρ₂₂ < (b₂ * uStar - c₂ * vStar) / ((k : ℝ) * Real.pi / L) ^ 2 →
        ∃ Λ : ℝ, ∀ ρ₁₂ : ℝ, Λ ≤ ρ₁₂ →
          ∃ u v : ℝ → ℝ, IsSKTSteadyState L d₁ d₂ ρ₁₁ ρ₁₂ ρ₂₁ ρ₂₂ a₁ a₂ b₁ b₂ c₁ c₂ u v ∧
            ¬ ∀ x ∈ Set.Icc 0 L, u x = u 0 ∧ v x = v 0)

/-! ## The Cauchy problem `∂ₜu = Δu + f(u)` and traveling fronts -/

/-- **Solution of the Cauchy problem for a reaction–diffusion equation with values in
$[0, 1]$.**

Let $E$ be a finite-dimensional real inner product space, let $f : \mathbb{R} \to \mathbb{R}$
and let $u_0 : E \to \mathbb{R}$. A function $u : \mathbb{R} \times E \to \mathbb{R}$, written
$u(t, x)$, is a solution of the Cauchy problem $\partial_t u = \Delta u + f(u)$ on $E$,
$u(0, \cdot) = u_0$, with values in $[0, 1]$, when:
1. for every $t > 0$, the function $u(t, \cdot)$ takes values in $[0, 1]$ and is of class $C^2$
   on $E$;
2. $u$ is continuous on $(0, \infty) \times E$;
3. for every $t > 0$ and every $x \in E$, the function $s \mapsto u(s, x)$ has derivative
   $\Delta u(t, \cdot)(x) + f(u(t, x))$ at $s = t$, where $\Delta$ is the Laplacian in the space
   variable;
4. the initial value is attained in $L^1_{\mathrm{loc}}$: for every real $R$,
   $\int_{|x| \le R} |u(t, x) - u_0(x)| \, dx \to 0$ as $t \to 0^+$, for Lebesgue measure.

Source: defined here. The equation is the one whose Cauchy problem P. C. Fife and J. B. McLeod,
*The approach of solutions of nonlinear diffusion equations to travelling front solutions*,
Arch. Ration. Mech. Anal. 65 (1977), 335–361, study in one space dimension as (1.1)–(1.2),
p. 335, and that M. Alfaro, *Fujita blow up phenomena and hair trigger effect: the role of
dispersal tails*, arXiv:1605.00891v1, 2016, Section 1, pp. 3–4, discusses on $\mathbb{R}^N$ for
$f(s) = s(1 - s)$ and $f(s) = s^{1+p}(1 - s)$. -/
structure IsReactionDiffusionSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : ℝ → ℝ) (u₀ : E → ℝ) (u : ℝ → E → ℝ) : Prop where
  mem_Icc : ∀ t : ℝ, 0 < t → ∀ x : E, u t x ∈ Set.Icc (0 : ℝ) 1
  continuousOn : ContinuousOn (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
  contDiff : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (u t)
  equation : ∀ t : ℝ, 0 < t → ∀ x : E,
    HasDerivAt (fun s => u s x) (Laplacian.laplacian (u t) x + f (u t x)) t
  initial_trace : ∀ R : ℝ,
    Tendsto (fun t => ∫ x in Metric.closedBall (0 : E) R, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0)

/-- **Traveling front joining $1$ to $0$.**

Let $f : \mathbb{R} \to \mathbb{R}$ and let $c$ be a real number. A pair of functions
$U, U' : \mathbb{R} \to \mathbb{R}$ is a traveling front of speed $c$ for
$\partial_t u = \partial_{xx} u + f(u)$ joining $1$ to $0$ when, at every point $z$, the function
$U$ has derivative $U'(z)$ and the function $U'$ has derivative $-cU'(z) - f(U(z))$ (so that
$u(t, x) = U(x - ct)$ solves the equation), $U$ takes values in $[0, 1]$, $U(z) \to 1$ as
$z \to -\infty$, and $U(z) \to 0$ as $z \to +\infty$.

Source: defined here. P. C. Fife and J. B. McLeod, *The approach of solutions of nonlinear
diffusion equations to travelling front solutions*, Arch. Ration. Mech. Anal. 65 (1977), 335–361,
define traveling fronts on p. 336, in the opposite orientation $U(-\infty) = 0$,
$U(+\infty) = 1$, and write the profile equation as (2.1), p. 340. -/
def IsTravelingFront (f : ℝ → ℝ) (c : ℝ) (U U' : ℝ → ℝ) : Prop :=
  (∀ z, HasDerivAt U (U' z) z ∧ HasDerivAt U' (-(c * U' z) - f (U z)) z) ∧
    (∀ z, U z ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0)

/-! ## Bramson's logarithmic correction for the Fisher–KPP equation -/

/-- **Bramson's logarithmic correction for the Fisher–KPP equation, as a statement to prove.**

Consider $\partial_t u = \partial_{xx} u + u(1 - u)$ on $\mathbb{R}$. A solution with initial
value $u_0$ is a function $u(t, x)$ such that, for every $t > 0$, $u(t, \cdot)$ takes values in
$[0, 1]$ and is of class $C^2$; $u$ is continuous on $(0, \infty) \times \mathbb{R}$; the equation
holds at every $t > 0$ and $x \in \mathbb{R}$; and
$\int_{-R}^{R} |u(t, x) - u_0(x)| \, dx \to 0$ as $t \to 0^+$ for every real $R$. A traveling
front of speed $2$ is a twice differentiable function $U : \mathbb{R} \to \mathbb{R}$ with
$U'' + 2U' + U(1 - U) = 0$, $0 < U < 1$, $U(z) \to 1$ as $z \to -\infty$ and $U(z) \to 0$ as
$z \to +\infty$. Let $u_0$ be measurable with values in $[0, 1]$, vanishing on a right half-line
$[x_1, \infty)$ and bounded below by some $\delta > 0$ on a left half-line $(-\infty, x_2]$; the
indicator function of $(-\infty, 0]$ is an example. Then a solution with initial value $u_0$
exists, and for every solution $u$ and every traveling front $U$ of speed $2$ there are real
constants $C$ and $m_0$ such that:
1. $u(t, x + 2t - \frac{3}{2}\log t) \to U(x - C)$ uniformly in $x \in \mathbb{R}$ as
   $t \to \infty$;
2. the front position $m(t) = \sup\{x : u(t, x) \ge 1/2\}$ satisfies
   $m(t) = 2t - \frac{3}{2}\log t + m_0 + o(1)$ as $t \to \infty$.

Source: J. Nolen, J.-M. Roquejoffre and L. Ryzhik, *Convergence to a single wave in the
Fisher-KPP equation*, Chin. Ann. Math. Ser. B 38 (2017), 629–646, Theorem 1.1, p. 630, for initial
values equal to $1$ on a left half-line and to $0$ on a right half-line; F. Hamel, J. Nolen,
J.-M. Roquejoffre and L. Ryzhik, *A short proof of the logarithmic Bramson correction in
Fisher-KPP equations*, Netw. Heterog. Media 8 (2013), 275–289, Section 1, display (5), which
reports the asymptotics of the level sets, and Theorems 1.1 and 1.2, for initial values vanishing
on a right half-line. Both works credit the precise asymptotics to Bramson: Nolen, Roquejoffre and
Ryzhik in their Theorem 1.1, and Hamel, Nolen, Roquejoffre and Ryzhik just before display (5).
The sources do not prove the existence clause, or the two limits
for every solution, in this exact solution class with the initial value attained in
$L^1_{\mathrm{loc}}$; they state the convergence to the front locally uniformly, or uniformly on a
half-line up to a bounded shift, not uniformly on $\mathbb{R}$. -/
theorem_wanted bramson_logarithmic_correction (u₀ : ℝ → ℝ) (hu₀ : Measurable u₀)
    (hu₀_mem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀_right : ∃ x₁ : ℝ, ∀ x, x₁ ≤ x → u₀ x = 0)
    (hu₀_left : ∃ x₂ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ x₂ → δ ≤ u₀ x) :
    (∃ u, IsReactionDiffusionSolution (fun s => s * (1 - s)) u₀ u) ∧
    ∀ u, IsReactionDiffusionSolution (fun s => s * (1 - s)) u₀ u →
      ∀ U U' : ℝ → ℝ, MathlibExt.Biology.Dynamics.FisherKPP.IsFront 1 1 2 U U' →
        ∃ C m₀ : ℝ,
          TendstoUniformly (fun t x => u t (x + (2 * t - 3 / 2 * Real.log t)))
            (fun x => U (x - C)) atTop ∧
          Tendsto (fun t => sSup {x | (1 / 2 : ℝ) ≤ u t x} - (2 * t - 3 / 2 * Real.log t))
            atTop (𝓝 m₀)

/-! ## Fife–McLeod global stability of bistable fronts -/

/-- **Fife–McLeod global exponential stability of bistable fronts, as a statement to prove.**

Let $f : \mathbb{R} \to \mathbb{R}$ be of class $C^1$ (only its values on $[0, 1]$ matter) and
bistable: $f(0) = f(1) = 0$, $f < 0$ on $(0, \alpha)$ and $f > 0$ on $(\alpha, 1)$ for some
$\alpha \in (0, 1)$, $f'(0) < 0$ and $f'(1) < 0$. Consider $\partial_t u = \partial_{xx} u + f(u)$
on $\mathbb{R}$. A traveling front of speed $c$ is a pair of functions $U, U'$ on $\mathbb{R}$
such that $U$ takes values in $[0, 1]$, $U$ has derivative $U'$, $U'$ has derivative
$-cU' - f(U)$ (so that $u(t, x) = U(x - ct)$ solves the equation), $U(z) \to 1$ as
$z \to -\infty$ and $U(z) \to 0$ as $z \to +\infty$. A solution with initial value $u_0$ is a
function $u(t, x)$ such that, for every $t > 0$, $u(t, \cdot)$ takes values in $[0, 1]$ and is of
class $C^2$; $u$ is continuous on $(0, \infty) \times \mathbb{R}$; the equation holds at every
$t > 0$ and $x \in \mathbb{R}$; and $\int_{-R}^{R} |u(t, x) - u_0(x)| \, dx \to 0$ as
$t \to 0^+$ for every real $R$. Then:
1. (existence) there is a traveling front of some speed $c$ with strictly decreasing profile $U$;
2. (uniqueness) any two traveling fronts have the same speed, and their profiles are translates
   of each other;
3. (speed sign) the speed $c$ of every traveling front has the sign of $\int_0^1 f$, and in fact
   $c\int_{\mathbb{R}} U'(z)^2 \, dz = \int_0^1 f$;
4. (global exponential stability) for every continuous $u_0$ with values in $[0, 1]$ that is
   bounded below by some $\beta > \alpha$ near $-\infty$ and bounded above by some $\beta < \alpha$
   near $+\infty$, a solution with initial value $u_0$ exists, and for every such solution $u$
   and every traveling front $U$ of speed $c$ there are real numbers $x_0$ and $K, \omega > 0$
   with $|u(t, x) - U(x - ct - x_0)| \le Ke^{-\omega t}$ for all $t > 0$ and $x \in \mathbb{R}$.

Fife and McLeod take $U(-\infty) = 0$ and $U(+\infty) = 1$ (p. 336); here the front is reflected
to $U(-\infty) = 1$, $U(+\infty) = 0$, so the speed changes sign.

Source: P. C. Fife and J. B. McLeod, *The approach of solutions of nonlinear diffusion equations
to travelling front solutions*, Arch. Ration. Mech. Anal. 65 (1977), 335–361, Lemma 2.1, p. 339,
and Corollary 2.3 and Theorem 2.4(c), p. 342, for clauses 1 and 2, the existence being credited
there to earlier work; p. 341 for clause 3, whose identity is their relation between the speed
and the integrals of $f$ and of $P$, where $P(U(z)) = U'(z)$; Theorem 3.1, p. 345, with the remark
after it on reflected data, for clause 4. The source does not prove the existence part of
clause 4 in this exact solution class with the initial value attained in $L^1_{\mathrm{loc}}$. -/
theorem_wanted fife_mcleod_bistable_front_stability (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (α : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hf₀ : f 0 = 0) (hf₁ : f 1 = 0)
    (hf_neg : ∀ s ∈ Set.Ioo 0 α, f s < 0) (hf_pos : ∀ s ∈ Set.Ioo α 1, 0 < f s)
    (hf'₀ : deriv f 0 < 0) (hf'₁ : deriv f 1 < 0) :
    (∃ (c : ℝ) (U U' : ℝ → ℝ), IsTravelingFront f c U U' ∧ StrictAnti U) ∧
    (∀ (c c₂ : ℝ) (U U' V V' : ℝ → ℝ), IsTravelingFront f c U U' →
      IsTravelingFront f c₂ V V' → c₂ = c ∧ ∃ s : ℝ, ∀ z, V z = U (z + s)) ∧
    (∀ (c : ℝ) (U U' : ℝ → ℝ), IsTravelingFront f c U U' →
      (0 < c ↔ 0 < ∫ s in (0 : ℝ)..1, f s) ∧ (c < 0 ↔ (∫ s in (0 : ℝ)..1, f s) < 0) ∧
      c * (∫ z, U' z ^ 2) = ∫ s in (0 : ℝ)..1, f s) ∧
    ∀ u₀ : ℝ → ℝ, Continuous u₀ → (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) →
      (∃ β, α < β ∧ ∀ᶠ x in atBot, β ≤ u₀ x) → (∃ β, β < α ∧ ∀ᶠ x in atTop, u₀ x ≤ β) →
      (∃ u, IsReactionDiffusionSolution f u₀ u) ∧
      ∀ u, IsReactionDiffusionSolution f u₀ u →
        ∀ (c : ℝ) (U U' : ℝ → ℝ), IsTravelingFront f c U U' →
          ∃ x₀ K ω : ℝ, 0 < K ∧ 0 < ω ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
            |u t x - U (x - c * t - x₀)| ≤ K * Real.exp (-(ω * t))

/-! ## Aronson–Weinberger hair-trigger effect and spreading speed -/

/-- **Aronson–Weinberger hair-trigger effect and spreading speed in the monostable case, as a
statement to prove.**

This is the form to prove here of results that the works named in the Source paragraph attribute
to Aronson and Weinberger. Let $d \ge 0$ be an integer and let $f : \mathbb{R} \to \mathbb{R}$ be
of class $C^1$ with $f(0) = f(1) = 0$, $f > 0$ on $(0, 1)$, and $\kappa s^{1 + 2/d} \le f(s)$
for all $s \in (0, \delta)$, for some $\kappa, \delta > 0$ (for $d = 0$ the exponent is read as
$1$).
Let $c^*$ be the minimal front speed of
$\partial_t u = \partial_{xx} u + f(u)$: the infimum of the real numbers $c$ for which there are
functions $U, U'$ on $\mathbb{R}$ such that $U$ takes values in $[0, 1]$, $U$ has derivative
$U'$, $U'$ has derivative $-cU' - f(U)$, $U(z) \to 1$ as $z \to -\infty$ and $U(z) \to 0$ as
$z \to +\infty$ (so that $u(t, x) = U(x - ct)$ is a traveling front of speed $c$ joining $1$ to
$0$). Consider $\partial_t u = \Delta u + f(u)$ on $\mathbb{R}^d$, with the Euclidean norm
$|x|$. A solution with initial value $u_0$ is a function $u(t, x)$ such that, for every $t > 0$,
$u(t, \cdot)$ takes values in $[0, 1]$ and is of class $C^2$; $u$ is continuous on
$(0, \infty) \times \mathbb{R}^d$; the equation holds at every $t > 0$ and $x \in \mathbb{R}^d$;
and $\int_{|x| \le R} |u(t, x) - u_0(x)| \, dx \to 0$ as $t \to 0^+$ for every real $R$. Let
$u_0 : \mathbb{R}^d \to \mathbb{R}$ be measurable with values in $[0, 1]$ and not almost
everywhere zero. Then:
1. (existence) a solution with initial value $u_0$ exists;
2. (hair trigger) every such solution tends to $1$ locally uniformly on $\mathbb{R}^d$ as
   $t \to \infty$;
3. (positive minimal speed) $c^* > 0$;
4. (spreading speed) if $u_0$ has compact support, every such solution satisfies, for every
   $\varepsilon > 0$ and all large $t$: $u(t, x) < \varepsilon$ whenever $|x| \ge ct$, for each
   $c > c^*$; and $u(t, x) > 1 - \varepsilon$ whenever $|x| \le ct$, for each $0 \le c < c^*$.

Source: M. Alfaro, *Fujita blow up phenomena and hair trigger effect: the role of dispersal
tails*, arXiv:1605.00891v1, 2016, Section 1, pp. 3–4, which attributes to Aronson and Weinberger
the hair-trigger effect for $f(s) = s^{1+p}(1 - s)$ on $\mathbb{R}^N$ when $0 < p \le 2/N$, and
its failure for some small data when $p > 2/N$; F. Hamel, J. Nolen, J.-M. Roquejoffre and
L. Ryzhik, *A short proof of the logarithmic Bramson correction in Fisher-KPP equations*, Netw.
Heterog. Media 8 (2013), 275–289, Section 1, displays (3) and (4), which attribute to them the
spreading speed $2\sqrt{f'(0)}$ in one dimension for Fisher–KPP nonlinearities, and the text
before display (12), which states that fronts of speed $c$ exist exactly when $c$ is at least that
speed; P. C. Fife and J. B. McLeod, *The approach of solutions of nonlinear diffusion equations to
travelling front solutions*, Arch. Ration. Mech. Anal. 65 (1977), 335–361, p. 337, which
attributes to them a positive asymptotic speed of spread for disturbances confined to a half-line.
These works report the results only in these model cases. The sources do not prove the statement
in this generality, nor the existence clause or the convergence clauses for every solution in
this exact solution class with the initial value attained in $L^1_{\mathrm{loc}}$. -/
theorem_wanted aronson_weinberger_hair_trigger (d : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hf₀ : f 0 = 0) (hf₁ : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < f s)
    (hf_small : ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧
      ∀ s ∈ Set.Ioo 0 δ, κ * s ^ (1 + 2 / (d : ℝ)) ≤ f s)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hu₀ : Measurable u₀)
    (hu₀_mem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀_ne : ¬ u₀ =ᵐ[volume] 0) :
    let cStar : ℝ := sInf {c : ℝ | ∃ U U' : ℝ → ℝ, IsTravelingFront f c U U'}
    (∃ u, IsReactionDiffusionSolution f u₀ u) ∧
    (∀ u, IsReactionDiffusionSolution f u₀ u → TendstoLocallyUniformly u (fun _ => 1) atTop) ∧
    0 < cStar ∧
    (HasCompactSupport u₀ → ∀ u, IsReactionDiffusionSolution f u₀ u →
      (∀ c : ℝ, cStar < c → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in atTop, ∀ x, c * t ≤ ‖x‖ → u t x < ε) ∧
      (∀ c : ℝ, 0 ≤ c → c < cStar → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ t in atTop, ∀ x, ‖x‖ ≤ c * t → 1 - ε < u t x))

/-- **Aronson–Weinberger spreading speed in the bistable case, as a statement to prove.**

This is the form to prove here of results that the works named in the Source paragraph attribute
to Aronson and Weinberger, or prove in one space dimension. Let $d \ge 0$ be an integer and let
$f : \mathbb{R} \to \mathbb{R}$ be of class $C^1$ and
bistable: $f(0) = f(1) = 0$, $f < 0$ on $(0, \alpha)$ and $f > 0$ on $(\alpha, 1)$ for some
$\alpha \in (0, 1)$, with $\int_0^1 f > 0$. Let $c^*$ be the minimal front speed of
$\partial_t u = \partial_{xx} u + f(u)$: the infimum of the real numbers $c$ for which there are
functions $U, U'$ on $\mathbb{R}$ such that $U$ takes values in $[0, 1]$, $U$ has derivative
$U'$, $U'$ has derivative $-cU' - f(U)$, $U(z) \to 1$ as $z \to -\infty$ and $U(z) \to 0$ as
$z \to +\infty$ (so that $u(t, x) = U(x - ct)$ is a traveling front of speed $c$ joining $1$ to
$0$). Consider $\partial_t u = \Delta u + f(u)$ on $\mathbb{R}^d$, with the Euclidean norm
$|x|$. A solution with initial value $u_0$ is a function $u(t, x)$ such that, for every $t > 0$,
$u(t, \cdot)$ takes values in $[0, 1]$ and is of class $C^2$; $u$ is continuous on
$(0, \infty) \times \mathbb{R}^d$; the equation holds at every $t > 0$ and $x \in \mathbb{R}^d$;
and $\int_{|x| \le R} |u(t, x) - u_0(x)| \, dx \to 0$ as $t \to 0^+$ for every real $R$. Then:
1. (positive speed) $c^* > 0$;
2. (existence) for every measurable $u_0 : \mathbb{R}^d \to \mathbb{R}$ with values in $[0, 1]$,
   a solution with initial value $u_0$ exists;
3. (no faster spreading) if moreover $u_0$ has compact support, every such solution satisfies,
   for every $c > c^*$ and $\varepsilon > 0$, $u(t, x) < \varepsilon$ whenever $|x| \ge ct$, for
   all large $t$;
4. (threshold and spreading) for every $\eta > 0$ with $\alpha + \eta < 1$ there is $R > 0$ such
   that, if moreover $u_0$ has compact support and $u_0 \ge \alpha + \eta$ on some closed ball of
   radius $R$, every such solution tends to $1$ locally uniformly on $\mathbb{R}^d$ and satisfies,
   for every $0 \le c < c^*$ and $\varepsilon > 0$, $u(t, x) > 1 - \varepsilon$ whenever
   $|x| \le ct$, for all large $t$.

Source: P. C. Fife and J. B. McLeod, *The approach of solutions of nonlinear diffusion equations
to travelling front solutions*, Arch. Ration. Mech. Anal. 65 (1977), 335–361, p. 341 and
Corollary 2.3 and Theorem 2.4(c), p. 342, for the bistable front, its unique speed and the sign of
that speed (clause 1), Theorem 3.2, p. 346, for the threshold and spreading of clause 4 in one
space dimension, and p. 337, which attributes to Aronson and Weinberger a positive asymptotic speed
of spread for disturbances that exceed a threshold. On p. 343 Fife and McLeod credit the
existence of the bistable front with $\int_0^1 f > 0$ to Theorem 4.2 of D. G. Aronson and
H. F. Weinberger, *Nonlinear diffusion in population genetics, combustion, and nerve pulse
propagation*, in *Partial Differential Equations and Related Topics*, Lecture Notes in Math. 446,
Springer, Berlin, 1975, 5–49 (not read; unverified), and to Theorem 4.1 of D. G. Aronson and
H. F. Weinberger, *Multidimensional nonlinear diffusion arising in population genetics*, Adv.
Math. 30 (1978), 33–76 (not read; unverified). Fife and McLeod also assume $f'(0) < 0$ and
$f'(1) < 0$. The sources do not prove the statement in $\mathbb{R}^d$, the existence clause, or
the convergence clauses for every solution, in this exact solution class with the initial value
attained in $L^1_{\mathrm{loc}}$. -/
theorem_wanted aronson_weinberger_bistable_spreading (d : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hf₀ : f 0 = 0) (hf₁ : f 1 = 0)
    (hf_neg : ∀ s ∈ Set.Ioo 0 α, f s < 0) (hf_pos : ∀ s ∈ Set.Ioo α 1, 0 < f s)
    (hf_int : 0 < ∫ s in (0 : ℝ)..1, f s) :
    let cStar : ℝ := sInf {c : ℝ | ∃ U U' : ℝ → ℝ, IsTravelingFront f c U U'}
    0 < cStar ∧
    (∀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ, Measurable u₀ → (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) →
      ∃ u, IsReactionDiffusionSolution f u₀ u) ∧
    (∀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ, Measurable u₀ → (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) →
      HasCompactSupport u₀ → ∀ u, IsReactionDiffusionSolution f u₀ u →
        ∀ c : ℝ, cStar < c → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ t in atTop, ∀ x, c * t ≤ ‖x‖ → u t x < ε) ∧
    ∀ η : ℝ, 0 < η → α + η < 1 → ∃ R : ℝ, 0 < R ∧
      ∀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ, Measurable u₀ → (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) →
        HasCompactSupport u₀ → (∃ x₀, ∀ x ∈ Metric.closedBall x₀ R, α + η ≤ u₀ x) →
        ∀ u, IsReactionDiffusionSolution f u₀ u →
          TendstoLocallyUniformly u (fun _ => 1) atTop ∧
          ∀ c : ℝ, 0 ≤ c → c < cStar → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ t in atTop, ∀ x, ‖x‖ ≤ c * t → 1 - ε < u t x

end WantedExt.Biology.SpatialInvasionDispersalEcologyWanted
