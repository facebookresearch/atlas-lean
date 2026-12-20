/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalanced
public import MathlibExt.Dynamics.ConservativeDissipativeDecomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Hamiltonian structure of chemical reaction rate equations

For a reaction network `N` on a finite set `S` of species (`ReactionNetwork`, each reaction one
direction) with rate constants `k`, the chemical Hamiltonian is

`H(p, x) = ∑_r k_r x^{y_r} (exp ⟨ν_r, p⟩ - 1)` (`chemicalHamiltonian`),

where `y_r` is the source complex of `r`, `ν_r` its reaction vector, `x^{y_r} = ∏_s x_s ^ y_{r,s}`
the mass-action monomial, `p ∈ ℝ^S` a momentum (in `EuclideanSpace ℝ S`, for gradients) and
`x ∈ ℝ^S` the concentrations (in `S → ℝ`, as for `ReactionNetwork.massActionField`). A reversible
reaction of Gao and Liu, with forward and backward rate constants `k⁺_j` and `k⁻_j`, is two
reactions here, one for each direction, and their Hamiltonian (1.16) is then `H`.

## Main results

* `chemicalHamiltonian_zero_left`: `H(0, x) = 0`.
* `gradient_chemicalHamiltonian_zero`: `∇ₚ H(0, x)` is the mass-action vector field, so the
  reaction rate equation is the zero-momentum Hamiltonian flow.
* `convexOn_chemicalHamiltonian`: `p ↦ H(p, x)` is convex for nonnegative rate constants and
  concentrations.
* `massActionField_conservative_dissipative`: for nonnegative rate constants and concentrations
  `x` and for `q` with `H(q, x) = 0`, the mass-action field is `W - K q` with `⟪W, q⟫ = 0` and
  `K` symmetric and positive semidefinite
  (`MathlibExt.Dynamics.ConservativeDissipative.conservative_dissipative_decomposition`).
* `lyapunov_massActionField`: for nonnegative rate constants, a function `ψ` that is
  differentiable along a nonnegative solution `x(t)` of the reaction rate equation on an interval
  (two-sided derivatives) with `H(∇ψ(x(t)), x(t)) = 0` is nonincreasing along it, and so is
  `φ ∘ ψ` for every nondecreasing `φ` differentiable at the values `ψ(x(t))`.
* `entropyProduction_eq_add`: for positive rate constants and concentrations `x`, a permutation
  `σ` sending each reaction to a reverse reaction, `q` with `H(q, x) = 0` and `k_B T ≥ 0`, the
  total entropy production rate `k_B T ∑_r Φ_r log (Φ_r / Φ_{σ r})` is the sum of the
  nonadiabatic part `k_B T ⟪K q, q⟫ ≥ 0` and the adiabatic part, `k_B T` times a sum of relative
  entropies of positive numbers, which is `≥ 0`.

## Implementation notes

The relative entropy of positive numbers `a, b` is written out as `a log (a / b) - a + b`, the
form Gao and Liu use (it is `b · klFun (a / b)` with Mathlib's `InformationTheory.klFun`). The
factor `k_B T` is kept as a parameter `kBT ≥ 0`.

The large-volume statements of the source (the Legendre dual of `H` as large-deviation rate
function, Theorems 2.6 and 2.7, and `ψ^ss = -lim V⁻¹ log π_V`) are not stated here; the
Hamilton–Jacobi characterization of the mean path (Proposition 3.1(iii), Corollary 3.5) is a
wanted statement in `WantedExt.Biology.ChemicalHamiltonJacobiWanted`.

## References

* [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
  reactions from a Hamiltonian viewpoint*][gao2022macroscopic]
-/

@[expose] public section

open MathlibExt.Biology.Dynamics.ComplexBalanced MathlibExt.Dynamics.ConservativeDissipative
open InnerProductSpace Set
open scoped RealInnerProductSpace

namespace Domains.Biology.Dynamics.ChemicalHamiltonian

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Chemical Hamiltonian.** For a reaction network on a finite set $S$ of species with finitely
many reactions $r$, reaction $r$ turning its source complex $y_r \in \mathbb{N}^S$ into its product
complex $y'_r \in \mathbb{N}^S$, with reaction vector $\nu_r = y'_r - y_r$ and rate constant
$k_r \in \mathbb{R}$, the chemical Hamiltonian at momentum $p \in \mathbb{R}^S$ and concentrations
$x \in \mathbb{R}^S$ is

$$H(p, x) = \sum_r \Phi_r(x) \left( e^{\langle \nu_r, p \rangle} - 1 \right), \qquad
\Phi_r(x) = k_r \prod_{s \in S} x_s^{y_{r,s}},$$

where $\langle \nu_r, p \rangle = \sum_s \nu_{r,s}\, p_s$ and $\Phi_r(x)$ is the mass-action flux of
$r$ (with $0^0 = 1$).

Source: introduced here, for the Hamiltonian $H(\vec p, \vec x)$ of [Y. Gao and J.-G. Liu, *Revisit
of macroscopic dynamics for some non-equilibrium chemical reactions from a Hamiltonian viewpoint*
((1.16), p. 6)][gao2022macroscopic], which is defined there for reversible reactions $j$ with
nonnegative forward and backward rate constants $k^\pm_j$ as the sum over $j$ of
$\Phi^+_j(\vec x)(e^{\vec\nu_j \cdot \vec p} - 1)$ and
$\Phi^-_j(\vec x)(e^{-\vec\nu_j \cdot \vec p} - 1)$, with the mass-action fluxes $\Phi^\pm_j$ of
(1.7) (p. 4); each reversible reaction $j$ is two reactions here, one for each direction. -/
noncomputable def chemicalHamiltonian (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (p : EuclideanSpace ℝ S) (x : S → ℝ) : ℝ :=
  ∑ r, N.rate k x r * (Real.exp (∑ s, ((N.prod r s : ℝ) - N.src r s) * p s) - 1)

/-- The reaction vector of `r` as a vector of the Euclidean space `ℝ^S`. -/
private noncomputable def reactionVec (N : ReactionNetwork S ρ) (r : ρ) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun s => (N.prod r s : ℝ) - N.src r s

omit [Fintype ρ] in
private theorem inner_reactionVec (N : ReactionNetwork S ρ) (r : ρ) (p : EuclideanSpace ℝ S) :
    ⟪reactionVec N r, p⟫ = ∑ s, ((N.prod r s : ℝ) - N.src r s) * p s := by
  simp only [reactionVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

private theorem chemicalHamiltonian_eq (N : ReactionNetwork S ρ) (k : ρ → ℝ) (x : S → ℝ) :
    (fun p => chemicalHamiltonian N k p x) =
      fun p => ∑ r, N.rate k x r * (Real.exp ⟪reactionVec N r, p⟫ - 1) := by
  funext p
  simp only [chemicalHamiltonian, inner_reactionVec]

/-- **The chemical Hamiltonian vanishes at zero momentum.** For a reaction network on a finite set
$S$ of species with finitely many reactions $r$, reaction $r$ turning its source complex
$y_r \in \mathbb{N}^S$ into its product complex $y'_r \in \mathbb{N}^S$, with reaction vector
$\nu_r = y'_r - y_r$, rate constant $k_r \in \mathbb{R}$ and concentrations $x \in \mathbb{R}^S$,
the chemical Hamiltonian
$H(p, x) = \sum_r k_r \prod_s x_s^{y_{r,s}} (e^{\langle \nu_r, p \rangle} - 1)$ satisfies
$H(0, x) = 0$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* ((3.1), p. 19)][gao2022macroscopic], which states it for the
Hamiltonian (1.16) of reversible reactions. -/
@[simp] theorem chemicalHamiltonian_zero_left (N : ReactionNetwork S ρ) (k : ρ → ℝ) (x : S → ℝ) :
    chemicalHamiltonian N k 0 x = 0 := by
  simp [chemicalHamiltonian]

-- The chemical Hamiltonian is smooth (indeed analytic) in the momentum.
theorem contDiff_chemicalHamiltonian (N : ReactionNetwork S ρ) (k : ρ → ℝ) (x : S → ℝ) :
    ContDiff ℝ ⊤ fun p => chemicalHamiltonian N k p x := by
  rw [chemicalHamiltonian_eq]
  refine ContDiff.sum fun r _ => contDiff_const.mul ?_
  have hlin : ContDiff ℝ ⊤ fun p : EuclideanSpace ℝ S => ⟪reactionVec N r, p⟫ :=
    (innerSL ℝ (reactionVec N r)).contDiff
  exact (Real.contDiff_exp.comp hlin).sub contDiff_const

/-- **The reaction rate equation is the zero-momentum Hamiltonian flow.** For a reaction network on
a finite set $S$ of species with finitely many reactions $r$, reaction $r$ turning its source
complex $y_r \in \mathbb{N}^S$ into its product complex $y'_r \in \mathbb{N}^S$, with reaction
vector $\nu_r = y'_r - y_r$, rate constant $k_r \in \mathbb{R}$ and concentrations
$x \in \mathbb{R}^S$, the gradient in $p \in \mathbb{R}^S$ (with the Euclidean inner product) of the
chemical Hamiltonian $H(p, x) = \sum_r \Phi_r(x) (e^{\langle \nu_r, p \rangle} - 1)$ at $p = 0$ is
the mass-action vector field:

$$\nabla_p H(0, x) = \sum_r \Phi_r(x)\, \nu_r, \qquad \Phi_r(x) = k_r \prod_s x_s^{y_{r,s}}.$$

So the reaction rate equation $\dot x = \sum_r \Phi_r(x)\, \nu_r$ is $\dot x = \nabla_p H(0, x)$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* ((1.21), p. 7; (2.43), p. 17)][gao2022macroscopic], which
states it for the Hamiltonian (1.16) of reversible reactions and the reaction rate equation (1.6).
-/
theorem gradient_chemicalHamiltonian_zero (N : ReactionNetwork S ρ) (k : ρ → ℝ) (x : S → ℝ) :
    gradient (fun p => chemicalHamiltonian N k p x) 0 =
      WithLp.toLp 2 (N.massActionField k x) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, chemicalHamiltonian_eq]
  have hterm : ∀ r ∈ (Finset.univ : Finset ρ),
      HasFDerivAt (fun p : EuclideanSpace ℝ S => N.rate k x r * (Real.exp ⟪reactionVec N r, p⟫ - 1))
        (N.rate k x r • innerSL ℝ (reactionVec N r)) 0 := by
    intro r _
    have hlin : HasFDerivAt (fun p : EuclideanSpace ℝ S => ⟪reactionVec N r, p⟫)
        (innerSL ℝ (reactionVec N r)) 0 := (innerSL ℝ (reactionVec N r)).hasFDerivAt
    have hexp := (hlin.exp.sub_const 1).const_mul (N.rate k x r)
    simpa using hexp
  convert HasFDerivAt.fun_sum hterm using 1
  ext v
  simp only [toDual_apply_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, reactionVec, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, ReactionNetwork.massActionField, ReactionNetwork.rate, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Convexity of the chemical Hamiltonian.** For a reaction network on a finite set $S$ of species
with finitely many reactions $r$, reaction $r$ turning its source complex $y_r \in \mathbb{N}^S$
into its product complex $y'_r \in \mathbb{N}^S$, with reaction vector $\nu_r = y'_r - y_r$,
nonnegative rate constant $k_r \ge 0$, and nonnegative concentrations $x \in \mathbb{R}^S$, the
chemical Hamiltonian
$p \mapsto H(p, x) = \sum_r k_r \prod_s x_s^{y_{r,s}} (e^{\langle \nu_r, p \rangle} - 1)$ is convex
on $\mathbb{R}^S$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* (§2.4, p. 16; Lemma 2.4, p. 15)][gao2022macroscopic], which
states that the Hamiltonian (1.16) is convex in $\vec p$ and, by Lemma 2.4, strictly convex on the
span of the reaction vectors. -/
theorem convexOn_chemicalHamiltonian (N : ReactionNetwork S ρ) {k : ρ → ℝ} {x : S → ℝ}
    (hk : ∀ r, 0 ≤ k r) (hx : ∀ s, 0 ≤ x s) :
    ConvexOn ℝ univ fun p => chemicalHamiltonian N k p x := by
  classical
  rw [chemicalHamiltonian_eq]
  have hterm : ∀ r, ConvexOn ℝ univ fun p : EuclideanSpace ℝ S =>
      N.rate k x r * (Real.exp ⟪reactionVec N r, p⟫ - 1) := by
    intro r
    have hΦ : 0 ≤ N.rate k x r :=
      mul_nonneg (hk r) (Finset.prod_nonneg fun s _ => pow_nonneg (hx s) _)
    have hexp : ConvexOn ℝ univ fun p : EuclideanSpace ℝ S => Real.exp ⟪reactionVec N r, p⟫ := by
      have := convexOn_exp.comp_linearMap (innerSL ℝ (reactionVec N r)).toLinearMap
      simpa [Function.comp_def] using this
    have := (hexp.add_const (-1)).smul hΦ
    simpa [sub_eq_add_neg, smul_eq_mul] using this
  have hsum : ∀ T : Finset ρ, ConvexOn ℝ univ fun p : EuclideanSpace ℝ S =>
      ∑ r ∈ T, N.rate k x r * (Real.exp ⟪reactionVec N r, p⟫ - 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | insert a T ha ih =>
      have := (hterm a).add ih
      simp only [Finset.sum_insert ha]
      exact this
  exact hsum Finset.univ

/-- **Conservative–dissipative decomposition of the mass-action field.** Consider a reaction network
on a finite set $S$ of species with finitely many reactions $r$, reaction $r$ turning its source
complex $y_r \in \mathbb{N}^S$ into its product complex $y'_r \in \mathbb{N}^S$, with reaction
vector $\nu_r = y'_r - y_r$, nonnegative rate constant $k_r \ge 0$, nonnegative concentrations
$x \in \mathbb{R}^S$ and the chemical Hamiltonian
$H(p, x) = \sum_r \Phi_r(x) (e^{\langle \nu_r, p \rangle} - 1)$, where
$\Phi_r(x) = k_r \prod_s x_s^{y_{r,s}}$ and $p \in \mathbb{R}^S$ carries the Euclidean inner
product. Let $q \in \mathbb{R}^S$ satisfy $H(q, x) = 0$ (for instance $q = \nabla \psi(x)$ for a
steady solution $\psi$ of the Hamilton–Jacobi equation, $H(\nabla \psi(x), x) = 0$). Then the
mass-action field $f(x) = \sum_r \Phi_r(x)\, \nu_r$ splits as $f(x) = W - K q$, where
$W = \int_0^1 \nabla_p H(\theta q, x)\, d\theta$ satisfies $\langle W, q \rangle = 0$ and
$K = \int_0^1 (1 - \theta)\, \nabla^2_{pp} H(\theta q, x)\, d\theta$ is symmetric and positive
semidefinite. Here $\nabla_p H(p, x)$ is the gradient of $H(\cdot, x)$ at $p$ and
$\nabla^2_{pp} H(p, x)$ its derivative in $p$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* (Theorem 3.2, p. 21; Corollary 3.5,
p. 23)][gao2022macroscopic], which states it for the Hamiltonian (1.16) of reversible reactions and
$q = \nabla \psi^{ss}(\vec x)$. -/
theorem massActionField_conservative_dissipative (N : ReactionNetwork S ρ) {k : ρ → ℝ}
    {x : S → ℝ} (q : EuclideanSpace ℝ S) (hk : ∀ r, 0 ≤ k r) (hx : ∀ s, 0 ≤ x s)
    (hq : chemicalHamiltonian N k q x = 0) :
    let W := conservativePart (fun p => chemicalHamiltonian N k p x) q
    let K := dissipationOperator (fun p => chemicalHamiltonian N k p x) q
    WithLp.toLp 2 (N.massActionField k x) = W - K q ∧ ⟪W, q⟫ = 0 ∧ K.IsPositive := by
  intro W K
  obtain ⟨hdec, horth, -, -, hK⟩ := conservative_dissipative_decomposition
    (fun p (y : S → ℝ) => chemicalHamiltonian N k p y) x q
    ((contDiff_chemicalHamiltonian N k x).of_le le_top) (convexOn_chemicalHamiltonian N hk hx)
    (chemicalHamiltonian_zero_left N k x) hq
  rw [gradient_chemicalHamiltonian_zero] at hdec
  exact ⟨hdec, horth, hK⟩

/-- **Steady solutions are Lyapunov functions of the reaction rate equation.** Consider a reaction
network on a finite set $S$ of species with finitely many reactions $r$, reaction $r$ turning its
source complex $y_r \in \mathbb{N}^S$ into its product complex $y'_r \in \mathbb{N}^S$, with
reaction vector $\nu_r = y'_r - y_r$, nonnegative rate constant $k_r \ge 0$, and the chemical
Hamiltonian $H(p, x) = \sum_r \Phi_r(x) (e^{\langle \nu_r, p \rangle} - 1)$, where
$\Phi_r(x) = k_r \prod_s x_s^{y_{r,s}}$ and $\mathbb{R}^S$ carries the Euclidean inner product. Let
$I \subseteq \mathbb{R}$ be an interval and $x : \mathbb{R} \to \mathbb{R}^S$ a solution of the
reaction rate equation $\dot x(t) = \sum_r \Phi_r(x(t))\, \nu_r$ (the two-sided derivative of $x$ on
$\mathbb{R}$, also at endpoints of $I$) at every $t \in I$ with $x(t) \ge 0$. Let
$\psi : \mathbb{R}^S \to \mathbb{R}$ be differentiable at each $x(t)$ with
$H(\nabla \psi(x(t)), x(t)) = 0$, and let $\varphi : \mathbb{R} \to \mathbb{R}$ be nondecreasing and
differentiable at each $\psi(x(t))$, $t \in I$. Then for every $t \in I$, with
$q = \nabla \psi(x(t))$ and $K = \int_0^1 (1 - \theta)\, \nabla^2_{pp} H(\theta q, x(t))\, d\theta$
($\nabla^2_{pp} H(p, y)$ the derivative in $p$ of the gradient $\nabla_p H(p, y)$ of $H(\cdot, y)$),

$$\frac{d}{dt} \varphi(\psi(x(t))) = -\varphi'(\psi(x(t)))\, \langle K q, q \rangle \le 0,$$

and $t \mapsto \varphi(\psi(x(t)))$ is nonincreasing on $I$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* (Corollary 3.5, p. 23; Theorem 3.2(ii), (3.17),
p. 21)][gao2022macroscopic], which states it for the Hamiltonian (1.16) of reversible reactions, a
steady solution $\psi^{ss}$ and any increasing function $\varphi$. -/
theorem lyapunov_massActionField (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 ≤ k r)
    (ψ : EuclideanSpace ℝ S → ℝ) (φ : ℝ → ℝ) (x : ℝ → S → ℝ) {I : Set ℝ} (hI : Convex ℝ I)
    (hx0 : ∀ t ∈ I, ∀ s, 0 ≤ x t s)
    (hψ : ∀ t ∈ I, DifferentiableAt ℝ ψ (WithLp.toLp 2 (x t)))
    (hsteady : ∀ t ∈ I, chemicalHamiltonian N k (gradient ψ (WithLp.toLp 2 (x t))) (x t) = 0)
    (hx : ∀ t ∈ I, HasDerivAt x (N.massActionField k (x t)) t)
    (hφ : ∀ t ∈ I, DifferentiableAt ℝ φ (ψ (WithLp.toLp 2 (x t)))) (hmono : Monotone φ) :
    (∀ t ∈ I, HasDerivAt (fun s => φ (ψ (WithLp.toLp 2 (x s))))
        (-(deriv φ (ψ (WithLp.toLp 2 (x t))) *
          ⟪dissipationOperator (fun p => chemicalHamiltonian N k p (x t))
              (gradient ψ (WithLp.toLp 2 (x t))) (gradient ψ (WithLp.toLp 2 (x t))),
            gradient ψ (WithLp.toLp 2 (x t))⟫)) t ∧
      -(deriv φ (ψ (WithLp.toLp 2 (x t))) *
          ⟪dissipationOperator (fun p => chemicalHamiltonian N k p (x t))
              (gradient ψ (WithLp.toLp 2 (x t))) (gradient ψ (WithLp.toLp 2 (x t))),
            gradient ψ (WithLp.toLp 2 (x t))⟫) ≤ 0) ∧
    AntitoneOn (fun s => φ (ψ (WithLp.toLp 2 (x s)))) I := by
  have hxE : ∀ t ∈ I, HasDerivAt (fun s => WithLp.toLp 2 (x s))
      (gradient (fun p => chemicalHamiltonian N k p (WithLp.ofLp (WithLp.toLp 2 (x t)))) 0) t := by
    intro t ht
    rw [WithLp.ofLp_toLp, gradient_chemicalHamiltonian_zero]
    have := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (x t)).comp_hasDerivAt t (hx t ht)
    exact this
  exact lyapunov_of_steadySolution (fun p y => chemicalHamiltonian N k p (WithLp.ofLp y)) ψ φ
    (fun s => WithLp.toLp 2 (x s)) hI
    (fun t _ => (contDiff_chemicalHamiltonian N k (x t)).of_le le_top)
    (fun t ht => convexOn_chemicalHamiltonian N hk (hx0 t ht))
    (fun t _ => chemicalHamiltonian_zero_left N k (x t)) hψ hsteady hxE hφ hmono

/-- **Adiabatic and nonadiabatic entropy production.** Consider a reaction network on a finite set
$S$ of species with finitely many reactions $r$, reaction $r$ turning its source complex
$y_r \in \mathbb{N}^S$ into its product complex $y'_r \in \mathbb{N}^S$, with reaction vector
$\nu_r = y'_r - y_r$, positive rate constant $k_r > 0$, positive concentrations
$x \in \mathbb{R}^S$, and a permutation $\sigma$ of the reactions such that $\sigma(r)$ is a reverse
of $r$: its source complex is $y'_r$ and its product complex is $y_r$. Let
$\Phi_r = k_r \prod_s x_s^{y_{r,s}}$ be the mass-action fluxes,
$H(p, x) = \sum_r \Phi_r (e^{\langle \nu_r, p \rangle} - 1)$ the chemical Hamiltonian on
$\mathbb{R}^S$ with the Euclidean inner product, $q \in \mathbb{R}^S$ with $H(q, x) = 0$,
$a_r = \langle \nu_r, q \rangle$,
$K = \int_0^1 (1 - \theta)\, \nabla^2_{pp} H(\theta q, x)\, d\theta$ (with $\nabla^2_{pp} H(p, x)$
the derivative in $p$ of the gradient of $H(\cdot, x)$), and $k_B T \ge 0$. With the relative
entropy $\mathrm{KL}(u \,\|\, v) = u \log(u / v) - u + v$ of positive numbers $u, v$ (not of
probability vectors), put

$$T \dot S_{tot} = k_B T \sum_r \Phi_r \log \frac{\Phi_r}{\Phi_{\sigma(r)}}, \qquad
T \dot S_{na} = k_B T \langle K q, q \rangle, \qquad
T \dot S_a = k_B T \sum_r \mathrm{KL}\left(\Phi_r \,\middle\|\, \Phi_{\sigma(r)} e^{-a_r}\right).$$

Then $T \dot S_{tot} = T \dot S_{na} + T \dot S_a$, the three rates are nonnegative, and so is every
term $\mathrm{KL}(\Phi_r \,\|\, \Phi_{\sigma(r)} e^{-a_r})$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* (Proposition 3.7, (3.34)–(3.37), pp. 24–25; KL after (1.24),
p. 7)][gao2022macroscopic], which states it for reversible reactions $j$ with forward and backward
fluxes $\Phi^\pm_j$, $q = \nabla \psi^{ss}(\vec x)$, total rate
$k_B T \sum_j (\Phi^+_j - \Phi^-_j) \log(\Phi^+_j / \Phi^-_j)$, and adiabatic rate $k_B T$ times the
sum over $j$ of $\mathrm{KL}(\Phi^+_j \,\|\, \Phi^-_j e^{-\vec\nu_j \cdot \nabla \psi^{ss}})$ and
$\mathrm{KL}(\Phi^-_j \,\|\, \Phi^+_j e^{\vec\nu_j \cdot \nabla \psi^{ss}})$; each such reaction $j$
is two reactions here, one for each direction, and sending each direction to the other is one choice
of $\sigma$. -/
theorem entropyProduction_eq_add (N : ReactionNetwork S ρ) {k : ρ → ℝ} (σ : Equiv.Perm ρ)
    (hσ : ∀ r, N.src (σ r) = N.prod r ∧ N.prod (σ r) = N.src r) {kBT : ℝ} (hT : 0 ≤ kBT)
    {x : S → ℝ} (q : EuclideanSpace ℝ S) (hk : ∀ r, 0 < k r) (hx : ∀ s, 0 < x s)
    (hq : chemicalHamiltonian N k q x = 0) :
    let Φ := N.rate k x
    let a := fun r => ∑ s, ((N.prod r s : ℝ) - N.src r s) * q s
    let K := dissipationOperator (fun p => chemicalHamiltonian N k p x) q
    let total := kBT * ∑ r, Φ r * Real.log (Φ r / Φ (σ r))
    let nonadiabatic := kBT * ⟪K q, q⟫
    let adiabatic := kBT * ∑ r, (Φ r * Real.log (Φ r / (Φ (σ r) * Real.exp (-a r))) - Φ r +
      Φ (σ r) * Real.exp (-a r))
    total = nonadiabatic + adiabatic ∧ 0 ≤ nonadiabatic ∧ 0 ≤ adiabatic ∧ 0 ≤ total ∧
      ∀ r, 0 ≤ Φ r * Real.log (Φ r / (Φ (σ r) * Real.exp (-a r))) - Φ r +
        Φ (σ r) * Real.exp (-a r) := by
  intro Φ a K total nonadiabatic adiabatic
  have hΦ : ∀ r, 0 < Φ r := fun r =>
    mul_pos (hk r) (Finset.prod_pos fun s _ => pow_pos (hx s) _)
  obtain ⟨hdec, horth, hKpos⟩ := massActionField_conservative_dissipative N q
    (fun r => (hk r).le) (fun s => (hx s).le) hq
  -- each relative-entropy term is nonnegative: `u log (u / v) - u + v = v · klFun (u / v)`
  have hkl : ∀ r, 0 ≤ Φ r * Real.log (Φ r / (Φ (σ r) * Real.exp (-a r))) - Φ r +
      Φ (σ r) * Real.exp (-a r) := by
    intro r
    have hv : 0 < Φ (σ r) * Real.exp (-a r) := mul_pos (hΦ _) (Real.exp_pos _)
    have h := InformationTheory.klFun_nonneg (div_pos (hΦ r) hv).le
    have hc : (Φ (σ r) * Real.exp (-a r)) * (Φ r / (Φ (σ r) * Real.exp (-a r))) = Φ r :=
      mul_div_cancel₀ _ hv.ne'
    have heq : Φ r * Real.log (Φ r / (Φ (σ r) * Real.exp (-a r))) - Φ r +
        Φ (σ r) * Real.exp (-a r) = (Φ (σ r) * Real.exp (-a r)) *
          InformationTheory.klFun (Φ r / (Φ (σ r) * Real.exp (-a r))) := by
      unfold InformationTheory.klFun
      rw [mul_sub, mul_add, ← mul_assoc, hc, mul_one]
      ring
    rw [heq]
    exact mul_nonneg hv.le h
  -- `a (σ r) = -a r`
  have ha : ∀ r, a (σ r) = -a r := by
    intro r
    simp only [a, (hσ r).1, (hσ r).2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  -- the pairing `∑ r, Φ r a r = ⟪f(x), q⟫ = -⟪K q, q⟫`
  have hpair : ∑ r, Φ r * a r = -⟪K q, q⟫ := by
    have h1 : ⟪WithLp.toLp 2 (N.massActionField k x), q⟫ = ∑ r, Φ r * a r := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        ReactionNetwork.massActionField, Φ, a, ReactionNetwork.rate, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [← h1, hdec, inner_sub_left, horth, zero_sub]
  -- `H(q, x) = ∑ r, Φ r (e^{a r} - 1) = 0`
  have hH : ∑ r, Φ r * (Real.exp (a r) - 1) = 0 := hq
  -- reindexing by `σ`
  have hre : ∑ r, Φ (σ r) * Real.exp (-a r) = ∑ r, Φ r * Real.exp (a r) := by
    rw [← Equiv.sum_comp σ (fun r => Φ r * Real.exp (a r))]
    exact Finset.sum_congr rfl fun r _ => by rw [ha r]
  have hlog : ∀ r, Real.log (Φ r / (Φ (σ r) * Real.exp (-a r))) =
      Real.log (Φ r / Φ (σ r)) + a r := by
    intro r
    rw [div_mul_eq_div_div, Real.log_div (div_pos (hΦ r) (hΦ _)).ne' (Real.exp_pos _).ne',
      Real.log_exp, sub_neg_eq_add]
  have hident : ∑ r, (Φ r * Real.log (Φ r / (Φ (σ r) * Real.exp (-a r))) - Φ r +
      Φ (σ r) * Real.exp (-a r)) = ∑ r, Φ r * Real.log (Φ r / Φ (σ r)) - ⟪K q, q⟫ := by
    simp only [hlog, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, hre]
    have : ∑ r, Φ r * Real.exp (a r) = ∑ r, Φ r := by
      have h2 : ∑ r, Φ r * (Real.exp (a r) - 1) = ∑ r, Φ r * Real.exp (a r) - ∑ r, Φ r := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
    rw [this, hpair]
    ring
  have hnn : 0 ≤ ⟪K q, q⟫ := hKpos.inner_nonneg_left q
  have hsum_nn : 0 ≤ ∑ r, (Φ r * Real.log (Φ r / (Φ (σ r) * Real.exp (-a r))) - Φ r +
      Φ (σ r) * Real.exp (-a r)) := Finset.sum_nonneg fun r _ => hkl r
  have htot : total = nonadiabatic + adiabatic := by
    simp only [total, nonadiabatic, adiabatic]
    rw [hident]
    ring
  refine ⟨htot, mul_nonneg hT hnn, mul_nonneg hT hsum_nn, ?_, hkl⟩
  rw [htot]
  exact add_nonneg (mul_nonneg hT hnn) (mul_nonneg hT hsum_nn)

end Domains.Biology.Dynamics.ChemicalHamiltonian
