/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import MathlibExt.Analysis.Calculus.LevelCurveCrossings
import MathlibExt.Analysis.ODE.PlanarLinearization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Sign

/-!
# The chemostat with flocculation

A species grows in a chemostat with dilution rate $D$ and input substrate concentration $S_{in}$.
Isolated individuals (biomass $u$, growth rate $f(S)$, removal rate $D_0$) aggregate with isolated
individuals and flocs at rate $a(u + v)u$, and flocs (biomass $v$, growth rate $g(S)$, removal rate
$D_1$) split at rate $bv$. When flocculation and splitting are fast, with rates $a/\varepsilon$ and
$b/\varepsilon$ and $\varepsilon \to 0^+$, the substrate $S$ and the sum $x = u + v$ of the two
biomasses along a solution from an initial state $(S_0, u_0, v_0)$ with $u_0 + v_0 \ge 0$ are
approximated, under the hypotheses of `tendstoUniformlyOn_reduction`, by the solution of the
reduced chemostat

$$\dot S = D(S_{in} - S) - \mu(S, x)x, \qquad \dot x = (\mu(S, x) - d(x))x$$

from the matching initial state $(S_0, u_0 + v_0)$. In the reduced chemostat, the growth rate $\mu$
and the removal rate $d$ can depend on the biomass $x$.

## Main definitions

* `field`: the vector field of the model with flocculation and splitting rates $a/\varepsilon$
  and $b/\varepsilon$, on states $(S, u, v)$.
* `reducedGrowth`, `reducedRemoval`, `isolatedFraction`: $\mu(S, x)$, $d(x)$ and
  $p(x) = b/(b + ax)$ of the reduction.
* `reducedField`, `reducedJacobian`: the reduced chemostat for any $\mu$ and $d$, on states
  $(S, x)$, and its Jacobian matrix.
* `IsPositiveEquilibrium`, `IsBreakEven`, `Hypotheses`: positive equilibria, the break-even levels
  $\ell_0 = f^{-1}(D_0)$ and $\ell_1 = g^{-1}(D_1)$, and the hypotheses H0–H2 on $\mu$ and $d$.
* `field_def`, `isolatedFraction_def`, `reducedGrowth_def`, `reducedRemoval_def`,
  `reducedField_def`, `reducedJacobian_def`, `isPositiveEquilibrium_iff`, `isBreakEven_iff`: these
  definitions unfolded.

## Main results

* `tendstoUniformlyOn_reduction`: for $f$ and $g$ continuously differentiable on $\mathbb{R}$,
  $a, b > 0$, an initial state $(S_0, u_0, v_0)$ with $u_0 + v_0 \ge 0$, and given solutions on
  $[0, T]$ of the full model from $(S_0, u_0, v_0)$, for every small enough $\varepsilon > 0$, and
  of the reduced model from the matching state $(S_0, u_0 + v_0)$, as $\varepsilon \to 0^+$, $S$
  and $x$ converge to the reduced solution uniformly on $[0, T]$, and $u$ and $v$ converge to
  $p(\bar x)\bar x$ and $(1 - p(\bar x))\bar x$ uniformly on $[t_0, T]$ for $t_0 > 0$. The
  extension to $[0, \infty)$, for the same matching initial states with $S_0 \ge 0$, $u_0 > 0$ and
  $v_0 \ge 0$ and when the reduced solution converges to an equilibrium that is asymptotically
  stable, is the target statement
  `WantedExt.Biology.ChemostatFlocculationWanted.tendstoUniformlyOn_Ici_reduction`.
* `hasFDerivAt_reducedField`: where $\mu$ and $d$ are differentiable, `reducedJacobian` is the
  Jacobian matrix of `reducedField`.
* Under H0–H2, `washout_linearType`: the washout $(S_{in}, 0)$ is a saddle if $\ell_0 < S_{in}$,
  and a stable node, locally exponentially stable, if $0 \le S_{in} < \ell_0$.
* Under H0–H3, `existsUnique_isPositiveEquilibrium`: for $\ell_0 < \min(\ell_1, S_{in})$ there is
  exactly one positive equilibrium, a stable node that is locally exponentially stable; and
  `not_isPositiveEquilibrium`: for $S_{in} < \ell_0 < \ell_1$ there is none.
* Under H0–H2 and $D_1 > 0$, `exists_isPositiveEquilibrium`, `positiveEquilibria_odd`,
  `positiveEquilibria_even` and `bistable`: for $\ell_0 < S_{in}$ there is a positive equilibrium;
  and when no positive equilibrium is degenerate, their number is odd for $\ell_0 < S_{in}$ and even
  for $S_{in} < \ell_0$, in the order of increasing $x$ they are alternately stable nodes and
  saddles, and for $S_{in} < \ell_0$, if there is a positive equilibrium, a stable positive
  equilibrium coexists with the stable washout.

## References

* [R. Fekih-Salem, J. Harmand, C. Lobry, A. Rapaport and T. Sari, *Extensions of the chemostat model
  with flocculation* (§3 and §4)][fekihsalem2011flocculation] (not read; unverified).
-/

/- Implementation notes. The reduction is proved without Tikhonov's theorem: the deviation
w = u - p(x) x from the slow manifold satisfies ε w' = -(a x + b) w + O(ε), so it decays
like e^(-b t / (2 ε)) up to O(ε), and Grönwall's inequality for approximate solutions bounds
the slow variables after an initial layer of length √ε. With γ(x) = S_in - x d(x) / D and
k(x) = μ(γ(x), x) - d(x), the positive equilibria are the points (γ(x), x) with x > 0,
γ(x) ≥ 0 and k(x) = 0; at a positive equilibrium the Jacobian determinant is -D x k'(x), the
trace is negative and both eigenvalues are real; and simple zeros of k alternate in the sign
of k'. -/

public section

open Filter Set Topology
open MathlibExt.Biology.Dynamics.PlanarStability (linearType LinearType)
open MathlibExt.Analysis.ODE (IsLocallyExponentiallyStable)

namespace Domains.Biology.Dynamics.ChemostatFlocculation

/-! ### The models -/

/-- **The chemostat with fast flocculation.** Let $f, g : \mathbb{R} \to \mathbb{R}$ be the growth
rates of isolated individuals and of flocs, $D$ the dilution rate, $S_{in}$ the input substrate
concentration, $D_0$ and $D_1$ the removal rates of isolated individuals and of flocs, $a$ and $b$
the flocculation and splitting constants, and $\varepsilon$ a real number. At a state
$z = (S, u, v)$, with substrate concentration $S$, isolated biomass $u$ and biomass $v$ in flocs,
the field is the right-hand side $(\dot S, \dot u, \dot v)$ of

$$\dot S = D(S_{in} - S) - f(S)u - g(S)v,$$

$$\dot u = (f(S) - D_0)u - \frac{a}{\varepsilon}(u + v)u + \frac{b}{\varepsilon}v,$$

$$\dot v = (g(S) - D_1)v + \frac{a}{\varepsilon}(u + v)u - \frac{b}{\varepsilon}v,$$

where a quotient by $0$ is read as $0$; for $\varepsilon = 0$ the flocculation and splitting terms
are $0$.

Source: introduced here, for system (7) of [Fekih-Salem, Harmand, Lobry, Rapaport and Sari,
*Extensions of the chemostat model with flocculation* (§3, (7),
p. 5)][fekihsalem2011flocculation] (not read; unverified), which is written there for constants $a$
and $b$ and a small parameter $\varepsilon \ge 0$ (p. 4).
-/
noncomputable def field (f g : ℝ → ℝ) (D Sin D₀ D₁ a b ε : ℝ) (z : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  (D * (Sin - z.1) - f z.1 * z.2.1 - g z.1 * z.2.2,
    (f z.1 - D₀) * z.2.1 - a / ε * (z.2.1 + z.2.2) * z.2.1 + b / ε * z.2.2,
    (g z.1 - D₁) * z.2.2 + a / ε * (z.2.1 + z.2.2) * z.2.1 - b / ε * z.2.2)

-- Unfolds `field` (its body is not exposed to importing modules).
theorem field_def (f g : ℝ → ℝ) (D Sin D₀ D₁ a b ε : ℝ) (z : ℝ × ℝ × ℝ) :
    field f g D Sin D₀ D₁ a b ε z =
      (D * (Sin - z.1) - f z.1 * z.2.1 - g z.1 * z.2.2,
        (f z.1 - D₀) * z.2.1 - a / ε * (z.2.1 + z.2.2) * z.2.1 + b / ε * z.2.2,
        (g z.1 - D₁) * z.2.2 + a / ε * (z.2.1 + z.2.2) * z.2.1 - b / ε * z.2.2) :=
  by unfold field; rfl

/-- **Isolated fraction on the slow manifold.** For constants $a$ and $b$ and a total biomass $x$,
the number $p(x) = \frac{b}{b + ax}$, where a quotient by $0$ is read as $0$.

Source: introduced here, for $p(x)$ of [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions
of the chemostat model with flocculation* (§3,
p. 5)][fekihsalem2011flocculation] (not read; unverified), which is defined there for constants $a$
and $b$, as the fraction of isolated biomass on the slow manifold, where $u = p(x)x$ and
$v = (1 - p(x))x$ with $x = u + v$, and used in §4 (pp. 6–7) for $x \ge 0$. -/
noncomputable def isolatedFraction (a b x : ℝ) : ℝ := b / (b + a * x)

-- Unfolds `isolatedFraction` (its body is not exposed to importing modules).
theorem isolatedFraction_def (a b x : ℝ) : isolatedFraction a b x = b / (b + a * x) :=
  by unfold isolatedFraction; rfl

/-- **Growth rate of the reduced model with flocculation.** For growth rates $f$ and $g$ of isolated
individuals and of flocs, flocculation and splitting constants $a$ and $b$, a substrate
concentration $S$ and a total biomass $x$, the number
$\mu(S, x) = \frac{b f(S) + a x g(S)}{b + ax}$, where a quotient by $0$ is read as $0$.

Source: introduced here, for $\mu$ in (9) of [Fekih-Salem, Harmand, Lobry, Rapaport and Sari,
*Extensions of the chemostat model with flocculation* (§3, (9),
p. 5)][fekihsalem2011flocculation] (not read; unverified), which is defined there for constants $a$,
$b$ and the total biomass $x$, and studied in §4 (p. 6) for $x \ge 0$. -/
noncomputable def reducedGrowth (f g : ℝ → ℝ) (a b S x : ℝ) : ℝ :=
  (b * f S + a * x * g S) / (b + a * x)

-- Unfolds `reducedGrowth` (its body is not exposed to importing modules).
theorem reducedGrowth_def (f g : ℝ → ℝ) (a b S x : ℝ) :
    reducedGrowth f g a b S x = (b * f S + a * x * g S) / (b + a * x) :=
  by unfold reducedGrowth; rfl

/-- **Removal rate of the reduced model with flocculation.** For removal rates $D_0$ and $D_1$ of
isolated individuals and of flocs, flocculation and splitting constants $a$ and $b$ and a total
biomass $x$, the number $d(x) = \frac{b D_0 + a x D_1}{b + ax}$, where a quotient by $0$ is read as
$0$.

Source: introduced here, for $d$ in (9) of [Fekih-Salem, Harmand, Lobry, Rapaport and Sari,
*Extensions of the chemostat model with flocculation* (§3, (9),
p. 5)][fekihsalem2011flocculation] (not read; unverified), which is defined there for constants $a$,
$b$ and the total biomass $x$, and studied in §4 (p. 6) for $x \ge 0$. -/
noncomputable def reducedRemoval (a b D₀ D₁ x : ℝ) : ℝ :=
  (b * D₀ + a * x * D₁) / (b + a * x)

-- Unfolds `reducedRemoval` (its body is not exposed to importing modules).
theorem reducedRemoval_def (a b D₀ D₁ x : ℝ) :
    reducedRemoval a b D₀ D₁ x = (b * D₀ + a * x * D₁) / (b + a * x) :=
  by unfold reducedRemoval; rfl

/-- **The density-dependent reduced chemostat.** For a growth rate $\mu(S, x)$ and a removal rate
$d(x)$, functions of a substrate concentration $S$ and a biomass $x$, a dilution rate $D$ and an
input substrate concentration $S_{in}$, the right-hand side at $y = (S, x)$ of

$$\dot S = D(S_{in} - S) - \mu(S, x)x, \qquad \dot x = (\mu(S, x) - d(x))x.$$

Source: introduced here, for the reduced model (8) of [Fekih-Salem, Harmand, Lobry, Rapaport and
Sari, *Extensions of the chemostat model with flocculation* (§3, (8),
p. 5)][fekihsalem2011flocculation] (not read; unverified), which is written there with $\mu$ and $d$
given by (9), and studied in §4 (p. 6) for $\mu$ and $d$ satisfying its hypotheses H0–H4. -/
noncomputable def reducedField (μ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (D Sin : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (D * (Sin - y.1) - μ y.1 y.2 * y.2, (μ y.1 y.2 - d y.2) * y.2)

-- Unfolds `reducedField` (its body is not exposed to importing modules).
theorem reducedField_def (μ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (D Sin : ℝ) (y : ℝ × ℝ) :
    reducedField μ d D Sin y = (D * (Sin - y.1) - μ y.1 y.2 * y.2, (μ y.1 y.2 - d y.2) * y.2) :=
  by unfold reducedField; rfl

/-- **Jacobian matrix of the reduced chemostat.** For a growth rate $\mu(S, x)$, a removal rate
$d(x)$ and a dilution rate $D$, at $y = (S, x)$ the matrix

$$\begin{pmatrix} -D - x\,\partial_S\mu & -x\,\partial_x\mu - \mu \\
x\,\partial_S\mu & \mu - d + x\,\partial_x\mu - x\,d' \end{pmatrix},$$

with rows and columns in the order $(S, x)$, where $\mu$, $\partial_S\mu$ and $\partial_x\mu$ are
taken at $(S, x)$ and $d$, $d'$ at $x$. Here $\partial_S\mu$ is the derivative of
$s \mapsto \mu(s, x)$ at $S$, $\partial_x\mu$ that of $\xi \mapsto \mu(S, \xi)$ at $x$, and a
derivative that does not exist is read as $0$.

Source: introduced here, for the Jacobian matrix $J$ of the reduced model (8) of [Fekih-Salem,
Harmand, Lobry, Rapaport and Sari, *Extensions of the chemostat model with flocculation* (§4.2,
p. 9)][fekihsalem2011flocculation] (not read; unverified), which is computed there for $\mu$ and $d$
satisfying H0–H4. -/
noncomputable def reducedJacobian (μ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (D : ℝ) (y : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![-D - y.2 * deriv (fun S ↦ μ S y.2) y.1, -(y.2 * deriv (μ y.1) y.2) - μ y.1 y.2;
    y.2 * deriv (fun S ↦ μ S y.2) y.1,
    μ y.1 y.2 - d y.2 + y.2 * deriv (μ y.1) y.2 - y.2 * deriv d y.2]

-- Unfolds `reducedJacobian` (its body is not exposed to importing modules).
theorem reducedJacobian_def (μ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (D : ℝ) (y : ℝ × ℝ) :
    reducedJacobian μ d D y =
      !![-D - y.2 * deriv (fun S ↦ μ S y.2) y.1, -(y.2 * deriv (μ y.1) y.2) - μ y.1 y.2;
        y.2 * deriv (fun S ↦ μ S y.2) y.1,
        μ y.1 y.2 - d y.2 + y.2 * deriv (μ y.1) y.2 - y.2 * deriv d y.2] :=
  by unfold reducedJacobian; rfl

/-- **Positive equilibrium of the reduced chemostat.** For a growth rate $\mu(S, x)$, a removal rate
$d(x)$, a dilution rate $D$ and an input substrate concentration $S_{in}$, a state $y = (S, x)$ with
$S \ge 0$ and $x > 0$ at which the right-hand side of $\dot S = D(S_{in} - S) - \mu(S, x)x$,
$\dot x = (\mu(S, x) - d(x))x$ vanishes.

Source: [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the chemostat model with
flocculation* (§4.1, pp. 7–8)][fekihsalem2011flocculation] (not read; unverified), which finds there
the equilibria of the reduced model: the washout $(S_{in}, 0)$, and the states with
$\mu(S, x) = d(x)$ and $D(S_{in} - S) = x\,d(x)$; the conditions $S \ge 0$ and $x > 0$ are part of
this definition. -/
def IsPositiveEquilibrium (μ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (D Sin : ℝ) (y : ℝ × ℝ) : Prop :=
  0 ≤ y.1 ∧ 0 < y.2 ∧ reducedField μ d D Sin y = 0

-- Unfolds `IsPositiveEquilibrium` (its body is not exposed to importing modules).
theorem isPositiveEquilibrium_iff (μ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (D Sin : ℝ) (y : ℝ × ℝ) :
    IsPositiveEquilibrium μ d D Sin y ↔ 0 ≤ y.1 ∧ 0 < y.2 ∧ reducedField μ d D Sin y = 0 :=
  Iff.rfl

/-- **Break-even level.** For a function $h : \mathbb{R} \to \mathbb{R}$ and a real number $c$, an
extended real $l$ is the break-even level of $h$ at $c$ when either $l$ is the least $s \ge 0$ with
$h(s) = c$ (that is, $h(s) = c$ and $h(r) \ne c$ for $0 \le r < s$), or no $s \ge 0$ has $h(s) = c$
and $l = +\infty$.

Source: introduced here, for the levels $\lambda_0 = f^{-1}(D_0)$ and $\lambda_1 = g^{-1}(D_1)$ of
[Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the chemostat model with
flocculation* (§4, p. 6)][fekihsalem2011flocculation] (not read; unverified), which are defined
there for increasing $f$ and $g$, with $\lambda_k = +\infty$ when the equation has no solution. -/
def IsBreakEven (h : ℝ → ℝ) (c : ℝ) (l : EReal) : Prop :=
  (∃ s : ℝ, 0 ≤ s ∧ h s = c ∧ (∀ r : ℝ, 0 ≤ r → r < s → h r ≠ c) ∧ l = s) ∨
    (l = ⊤ ∧ ∀ s : ℝ, 0 ≤ s → h s ≠ c)

-- Unfolds `IsBreakEven` (its body is not exposed to importing modules).
theorem isBreakEven_iff (h : ℝ → ℝ) (c : ℝ) (l : EReal) :
    IsBreakEven h c l ↔
      (∃ s : ℝ, 0 ≤ s ∧ h s = c ∧ (∀ r : ℝ, 0 ≤ r → r < s → h r ≠ c) ∧ l = s) ∨
        (l = ⊤ ∧ ∀ s : ℝ, 0 ≤ s → h s ≠ c) :=
  Iff.rfl

/-- **Hypotheses H0–H2 on the one-species reduced model.** For a growth rate $\mu(S, x)$ and a
removal rate $d(x)$, functions of a substrate concentration $S$ and a biomass $x$, a dilution rate
$D$ and real numbers $D_0$, $D_1$, the conditions:

* $\mu$, as a function of $(S, x) \in \mathbb{R}^2$, is differentiable at every point with $S \ge 0$
  and $x \ge 0$, and $d$ is differentiable at every $x \ge 0$;
* (H0) $\mu(0, x) = 0$ for $x \ge 0$;
* (H1) $\partial_S\mu(S, x) > 0$ and $\partial_x\mu(S, x) < 0$ for $S > 0$ and $x \ge 0$;
* (H2) $d(0) = D_0$, $d(x) \to D_1$ as $x \to \infty$, $D_0 \le D$, and $d'(x) < 0$ and
  $(x\,d(x))' = d(x) + x\,d'(x) > 0$ for $x \ge 0$.

Source: [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the chemostat model with
flocculation* (§4, H0–H2, p. 6)][fekihsalem2011flocculation] (not read; unverified), which also
lists $\mu(S, x) > 0$ for $S > 0$, $d(x) > 0$ and $D_1 < D_0$, and states no differentiability
assumption. -/
structure Hypotheses (μ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (D D₀ D₁ : ℝ) : Prop where
  differentiableAt_growth : ∀ S x, 0 ≤ S → 0 ≤ x → DifferentiableAt ℝ (Function.uncurry μ) (S, x)
  differentiableAt_removal : ∀ x, 0 ≤ x → DifferentiableAt ℝ d x
  growth_zero : ∀ x, 0 ≤ x → μ 0 x = 0
  deriv_growth_left_pos : ∀ S x, 0 < S → 0 ≤ x → 0 < deriv (fun S ↦ μ S x) S
  deriv_growth_right_neg : ∀ S x, 0 < S → 0 ≤ x → deriv (μ S) x < 0
  removal_zero : d 0 = D₀
  tendsto_removal : Tendsto d atTop (𝓝 D₁)
  le_dilution : D₀ ≤ D
  deriv_removal_neg : ∀ x, 0 ≤ x → deriv d x < 0
  deriv_mul_removal_pos : ∀ x, 0 ≤ x → 0 < d x + x * deriv d x

/-! ### Partial derivatives and the Jacobian -/

section Jacobian

variable {μ : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {D Sin : ℝ}

/-- If `μ` is differentiable at `(S, x)` as a function of the pair, its partial derivative in
`S` there is the value of its Fréchet derivative at `(1, 0)`. -/
private theorem hasDerivAt_left {S x : ℝ} (hμ : DifferentiableAt ℝ (Function.uncurry μ) (S, x)) :
    HasDerivAt (fun S ↦ μ S x) (fderiv ℝ (Function.uncurry μ) (S, x) (1, 0)) S :=
  (hμ.hasFDerivAt.comp_hasDerivAt S ((hasDerivAt_id' S).prodMk (hasDerivAt_const S x)) :)

private theorem hasDerivAt_right {S x : ℝ} (hμ : DifferentiableAt ℝ (Function.uncurry μ) (S, x)) :
    HasDerivAt (μ S) (fderiv ℝ (Function.uncurry μ) (S, x) (0, 1)) x :=
  (hμ.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x S).prodMk (hasDerivAt_id' x)) :)

private theorem fderiv_apply {S x : ℝ} (hμ : DifferentiableAt ℝ (Function.uncurry μ) (S, x))
    (u v : ℝ) :
    fderiv ℝ (Function.uncurry μ) (S, x) (u, v) =
      u * deriv (fun S ↦ μ S x) S + v * deriv (μ S) x := by
  rw [(hasDerivAt_left hμ).deriv, (hasDerivAt_right hμ).deriv]
  have e : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The chain rule for `x ↦ μ(γ(x), x)`. -/
private theorem hasDerivAt_comp {γ : ℝ → ℝ} {γ' x : ℝ} (hγ : HasDerivAt γ γ' x)
    (hμ : DifferentiableAt ℝ (Function.uncurry μ) (γ x, x)) :
    HasDerivAt (fun x ↦ μ (γ x) x)
      (γ' * deriv (fun S ↦ μ S x) (γ x) + deriv (μ (γ x)) x) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (γ x, x)) (γ', (1 : ℝ)) x := hγ.prodMk (hasDerivAt_id x)
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (γ x, x)) x hμ.hasFDerivAt h1
  rw [fderiv_apply hμ, one_mul] at h2
  exact h2

/-- **Derivative of the reduced chemostat field.** Let $\mu(S, x)$ be differentiable, as a function
of $(S, x)$, at $y = (S, x)$, and let $d$ be differentiable at $x$. Then, for real $D$ and $S_{in}$,
the right-hand side $F(S, x) = (D(S_{in} - S) - \mu(S, x)x, (\mu(S, x) - d(x))x)$ of the reduced
chemostat has at $y$ a Fréchet derivative $L$ with
$L(u, v) = (J_{11}u + J_{12}v, J_{21}u + J_{22}v)$ for all real $u$ and $v$, where

$$J = \begin{pmatrix} -D - x\,\partial_S\mu & -x\,\partial_x\mu - \mu \\
x\,\partial_S\mu & \mu - d + x\,\partial_x\mu - x\,d' \end{pmatrix},$$

with $\mu$ and its partial derivatives taken at $(S, x)$, and $d$ and $d'$ at $x$.

Source: derived here; [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the chemostat
model with flocculation* (§4.2, p. 9)][fekihsalem2011flocculation] (not read; unverified) writes
this matrix as the Jacobian matrix of the reduced model, for $\mu$ and $d$ satisfying H0–H4. -/
theorem hasFDerivAt_reducedField {y : ℝ × ℝ} (hμ : DifferentiableAt ℝ (Function.uncurry μ) y)
    (hd : DifferentiableAt ℝ d y.2) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (reducedField μ d D Sin) L y ∧
      ∀ u v, L (u, v) =
        (reducedJacobian μ d D y 0 0 * u + reducedJacobian μ d D y 0 1 * v,
          reducedJacobian μ d D y 1 0 * u + reducedJacobian μ d D y 1 1 * v) := by
  obtain ⟨S, x⟩ := y
  have hφ := hμ.hasFDerivAt
  have hψ : HasFDerivAt (fun y : ℝ × ℝ ↦ d y.2)
      (deriv d x • ContinuousLinearMap.snd ℝ ℝ ℝ) (S, x) :=
    hd.hasDerivAt.comp_hasFDerivAt (S, x) hasFDerivAt_snd
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ D * (Sin - y.1) - Function.uncurry μ y * y.2) _ (S, x) :=
    ((hasFDerivAt_fst.const_sub Sin).const_mul D).sub (hφ.fun_mul hasFDerivAt_snd)
  have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ (Function.uncurry μ y - d y.2) * y.2) _ (S, x) :=
    (hφ.sub hψ).fun_mul hasFDerivAt_snd
  refine ⟨_, h1.prodMk h2, fun u v ↦ ?_⟩
  ext <;> simp [reducedJacobian, fderiv_apply hμ] <;> ring

end Jacobian

/-! ### Simple zeros of a real function on an interval -/

section Zeros

variable {k k' : ℝ → ℝ}

/-- Just right of a zero with nonzero derivative, `k` has the sign of the derivative. -/
private theorem eventually_right {z : ℝ} (hk : HasDerivAt k (k' z) z) (hz : k z = 0)
    (hne : k' z ≠ 0) : ∀ᶠ y in 𝓝[>] z, 0 < k' z * k y := by
  rcases hne.lt_or_gt with hneg | hpos
  · have h := eventually_nhdsWithin_sign_eq_of_deriv_neg (hk.deriv ▸ hneg) hz
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hyz
    rw [sign_neg (sub_neg.2 hyz), sign_eq_neg_one_iff] at hy
    exact mul_pos_of_neg_of_neg hneg hy
  · have h := eventually_nhdsWithin_sign_eq_of_deriv_pos (hk.deriv ▸ hpos) hz
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hyz
    rw [sign_pos (sub_pos.2 hyz), sign_eq_one_iff] at hy
    exact mul_pos hpos hy

/-- Just left of a zero with nonzero derivative, `k` has the sign opposite to the derivative. -/
private theorem eventually_left {z : ℝ} (hk : HasDerivAt k (k' z) z) (hz : k z = 0)
    (hne : k' z ≠ 0) : ∀ᶠ y in 𝓝[<] z, k' z * k y < 0 := by
  rcases hne.lt_or_gt with hneg | hpos
  · have h := eventually_nhdsWithin_sign_eq_of_deriv_neg (hk.deriv ▸ hneg) hz
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hyz
    rw [sign_pos (sub_pos.2 hyz), sign_eq_one_iff] at hy
    exact mul_neg_of_neg_of_pos hneg hy
  · have h := eventually_nhdsWithin_sign_eq_of_deriv_pos (hk.deriv ▸ hpos) hz
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hyz
    rw [sign_neg (sub_neg.2 hyz), sign_eq_neg_one_iff] at hy
    exact mul_neg_of_pos_of_neg hpos hy

/-- A continuous function without zeros on `[[p, q]]` has the same sign at `p` and `q`. -/
private theorem mul_pos_of_ne_zero {p q : ℝ} (hk : ContinuousOn k (uIcc p q))
    (hne : ∀ y ∈ uIcc p q, k y ≠ 0) : 0 < k p * k q := by
  have h := isPreconnected_uIcc.sign_eq_of_continuousOn hk hne left_mem_uIcc right_mem_uIcc
  rcases (hne p left_mem_uIcc).lt_or_gt with hp | hp
  · rw [sign_neg hp, eq_comm, sign_eq_neg_one_iff] at h
    exact mul_pos_of_neg_of_neg hp h
  · rw [sign_pos hp, eq_comm, sign_eq_one_iff] at h
    exact mul_pos hp h

/-- For `α < z` and `k` continuous on `[α, z]` with no zero on `[α, z)`, `k(z) = 0` and
derivative `k'(z) ≠ 0` at `z`, `k'(z)` has the sign opposite to `k(α)`. -/
private theorem deriv_mul_neg_of_first {α z : ℝ} (hαz : α < z) (hk : ContinuousOn k (Icc α z))
    (hz : k z = 0) (hne : ∀ y ∈ Ico α z, k y ≠ 0) (hd : HasDerivAt k (k' z) z) (hn : k' z ≠ 0) :
    k' z * k α < 0 := by
  obtain ⟨y₁, hy₁, hy₁I⟩ := ((eventually_left hd hz hn).and (Ioo_mem_nhdsLT hαz)).exists
  have hsub : uIcc α y₁ ⊆ Ico α z := by
    rw [uIcc_of_le hy₁I.1.le]
    exact Icc_subset_Ico_right hy₁I.2
  have hpos : 0 < k α * k y₁ :=
    mul_pos_of_ne_zero (hk.mono (hsub.trans Ico_subset_Icc_self)) fun y hy ↦ hne y (hsub hy)
  have hprod : k' z * k y₁ * (k α * k y₁) < 0 := mul_neg_of_neg_of_pos hy₁ hpos
  have e : k' z * k y₁ * (k α * k y₁) = k' z * k α * (k y₁ * k y₁) := by ring
  rw [e] at hprod
  have hsq : 0 < k y₁ * k y₁ := mul_self_pos.2 (hne y₁ ⟨hy₁I.1.le, hy₁I.2⟩)
  exact neg_of_mul_neg_left hprod hsq.le

/-- For `z < β` and `k` continuous on `[z, β]` with no zero on `(z, β]`, `k(z) = 0` and
derivative `k'(z) ≠ 0` at `z`, `k'(z)` has the sign of `k(β)`. -/
private theorem deriv_mul_pos_of_last {z β : ℝ} (hzβ : z < β) (hk : ContinuousOn k (Icc z β))
    (hz : k z = 0) (hne : ∀ y ∈ Ioc z β, k y ≠ 0) (hd : HasDerivAt k (k' z) z) (hn : k' z ≠ 0) :
    0 < k' z * k β := by
  obtain ⟨y₀, hy₀, hy₀I⟩ := ((eventually_right hd hz hn).and (Ioo_mem_nhdsGT hzβ)).exists
  have hsub : uIcc y₀ β ⊆ Ioc z β := by
    rw [uIcc_of_le hy₀I.2.le]
    exact Icc_subset_Ioc_iff hy₀I.2.le |>.2 ⟨hy₀I.1, le_rfl⟩
  have hpos : 0 < k y₀ * k β :=
    mul_pos_of_ne_zero (hk.mono (hsub.trans Ioc_subset_Icc_self)) fun y hy ↦ hne y (hsub hy)
  have hprod : 0 < k' z * k y₀ * (k y₀ * k β) := mul_pos hy₀ hpos
  have e : k' z * k y₀ * (k y₀ * k β) = k' z * k β * (k y₀ * k y₀) := by ring
  rw [e] at hprod
  exact pos_of_mul_pos_left hprod (mul_self_nonneg _)

/-- **Simple zeros alternate.** Let `k` be continuous on `[α, β]` with `k α ≠ 0 ≠ k β`, and
differentiable with nonzero derivative `k' z` at each zero `z ∈ (α, β)`. Then the zeros in
`(α, β)` are finitely many, `e 0 < e 1 < ⋯ < e (n - 1)`; the sign of `k' (e i)` is that of
`k α` exactly for odd `i`; and `n` is even exactly when `k α` and `k β` have the same sign. -/
private theorem simple_zeros {α β : ℝ} (hαβ : α < β) (hk : ContinuousOn k (Icc α β))
    (hkα : k α ≠ 0) (hkβ : k β ≠ 0)
    (hk' : ∀ z ∈ Ioo α β, k z = 0 → HasDerivAt k (k' z) z ∧ k' z ≠ 0) :
    ∃ n : ℕ, ∃ e : Fin n → ℝ, StrictMono e ∧ (∀ z, (z ∈ Ioo α β ∧ k z = 0) ↔ z ∈ range e) ∧
      (∀ i : Fin n, (0 < k' (e i) * k α ↔ Odd (i : ℕ))) ∧ (0 < k α * k β ↔ Even n) := by
  set Z : Set ℝ := {z | z ∈ Ioo α β ∧ k z = 0} with hZdef
  have hZeq : Z = Icc α β ∩ k ⁻¹' {0} := by
    ext z
    simp only [hZdef, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hz, hkz⟩
      exact ⟨Ioo_subset_Icc_self hz, hkz⟩
    · rintro ⟨hz, hkz⟩
      refine ⟨⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hkz⟩
      · rintro rfl; exact hkα hkz
      · rintro rfl; exact hkβ hkz
  have hZclosed : IsClosed Z := by
    rw [hZeq]; exact hk.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcpt : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed (hZeq ▸ inter_subset_left)
  have hZdisc : IsDiscrete Z := by
    refine isDiscrete_iff_nhdsNE.2 fun z hz ↦ ?_
    obtain ⟨hd, hn⟩ := hk' z hz.1 hz.2
    rw [inf_principal_eq_bot]
    filter_upwards [HasDerivAt.eventually_ne (c := 0) hd hn] with y hy hyZ
    exact hy hyZ.2
  have hZfin : Z.Finite := hZcpt.finite hZdisc
  set F := hZfin.toFinset with hF
  set e := F.orderEmbOfFin rfl with he
  have hrange : ∀ z, z ∈ Z ↔ z ∈ range e := by
    intro z
    rw [he, Finset.range_orderEmbOfFin, hF, Set.Finite.coe_toFinset]
  have hmem : ∀ i, e i ∈ Z := fun i ↦ (hrange _).2 ⟨i, rfl⟩
  have hmono : StrictMono e := e.strictMono
  have hZ' : ∀ z ∈ Z, ∃ i, e i = z := fun z hz ↦ (hrange z).1 hz
  have hd : ∀ i, HasDerivAt k (k' (e i)) (e i) := fun i ↦ (hk' _ (hmem i).1 (hmem i).2).1
  have hn : ∀ i, k' (e i) ≠ 0 := fun i ↦ (hk' _ (hmem i).1 (hmem i).2).2
  have hcont : ∀ {p q}, α ≤ p → q ≤ β → ContinuousOn k (Icc p q) :=
    fun hp hq ↦ hk.mono (Icc_subset_Icc hp hq)
  -- The sign of `k' (e i) * k α` alternates.
  have key : ∀ m (hm : m < F.card), (0 < k' (e ⟨m, hm⟩) * k α ↔ Odd m) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 := hmem ⟨0, hm⟩
      have hneg := deriv_mul_neg_of_first h0.1.1 (hcont le_rfl h0.1.2.le) h0.2
        (fun y hy hky ↦ by
          rcases eq_or_lt_of_le hy.1 with rfl | hαy
          · exact hkα hky
          · obtain ⟨j, rfl⟩ := hZ' y ⟨⟨hαy, hy.2.trans h0.1.2⟩, hky⟩
            have hj := hmono.lt_iff_lt.1 hy.2
            simp only [Fin.lt_def] at hj
            omega)
        (hd _) (hn _)
      simp only [Nat.not_odd_zero, iff_false, not_lt]
      exact hneg.le
    | succ m ih =>
      intro hm
      have hm' : m < F.card := Nat.lt_of_succ_lt hm
      have h1 := hmem ⟨m, hm'⟩
      have h2 := hmem ⟨m + 1, hm⟩
      have h12 : e ⟨m, hm'⟩ < e ⟨m + 1, hm⟩ := hmono (by simp [Fin.lt_def])
      have hneg := PlanarLevelCurve.mul_deriv_neg_of_consecutive_zeros h12
        ((hcont h1.1.1.le h2.1.2.le).mono Ioo_subset_Icc_self) h1.2 h2.2
        (fun y hy hky ↦ by
          obtain ⟨j, rfl⟩ := hZ' y ⟨⟨h1.1.1.trans hy.1, hy.2.trans h2.1.2⟩, hky⟩
          have hj1 := hmono.lt_iff_lt.1 hy.1
          have hj2 := hmono.lt_iff_lt.1 hy.2
          simp only [Fin.lt_def] at hj1 hj2
          omega)
        (hd _) (hd _) (hn _) (hn _)
      rw [Nat.odd_add_one, ← ih hm']
      have hα2 : 0 < k α * k α := mul_self_pos.2 hkα
      constructor
      · intro hpos hpos'
        have : 0 < k' (e ⟨m, hm'⟩) * k α * (k' (e ⟨m + 1, hm⟩) * k α) := mul_pos hpos' hpos
        nlinarith
      · intro hnot
        push Not at hnot
        have hne' : k' (e ⟨m, hm'⟩) * k α ≠ 0 := mul_ne_zero (hn _) hkα
        have hlt : k' (e ⟨m, hm'⟩) * k α < 0 := lt_of_le_of_ne hnot hne'
        nlinarith
  refine ⟨F.card, e, hmono, hrange, fun i ↦ key i.1 i.2, ?_⟩
  -- Parity.
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [h0]
    refine iff_of_true ?_ ⟨0, rfl⟩
    apply mul_pos_of_ne_zero (hk.mono (by rw [uIcc_of_le hαβ.le])) fun y hy hky ↦ ?_
    rw [uIcc_of_le hαβ.le] at hy
    rcases eq_or_lt_of_le hy.1 with rfl | hαy
    · exact hkα hky
    rcases eq_or_lt_of_le hy.2 with rfl | hyβ
    · exact hkβ hky
    obtain ⟨j, -⟩ := hZ' y ⟨⟨hαy, hyβ⟩, hky⟩
    have hj := j.2
    omega
  · obtain ⟨m, hm⟩ : ∃ m, F.card = m + 1 := ⟨F.card - 1, by omega⟩
    set l : Fin F.card := ⟨m, by omega⟩ with hl
    have hlm := hmem l
    have hlast := deriv_mul_pos_of_last hlm.1.2 (hcont hlm.1.1.le le_rfl) hlm.2
      (fun y hy hky ↦ by
        rcases eq_or_lt_of_le hy.2 with rfl | hyβ
        · exact hkβ hky
        obtain ⟨j, rfl⟩ := hZ' y ⟨⟨hlm.1.1.trans hy.1, hyβ⟩, hky⟩
        have hj := hmono.lt_iff_lt.1 hy.1
        have hj' := j.2
        simp only [Fin.lt_def, hl] at hj
        omega)
      (hd l) (hn l)
    have hkl : 0 < k' (e l) * k α ↔ Odd m := key m (by omega)
    have hpar : Odd m ↔ Even F.card := by
      rw [hm, Nat.even_add_one, Nat.not_even_iff_odd]
    rw [← hpar, ← hkl]
    have hk2 : 0 < k' (e l) * k' (e l) := mul_self_pos.2 (hn l)
    have hβ2 : 0 < k β * k β := mul_self_pos.2 hkβ
    have e1 : k' (e l) * k α * (k β * k β) = k' (e l) * k β * (k α * k β) := by ring
    have e2 : k α * k β * (k' (e l) * k' (e l)) = k' (e l) * k α * (k' (e l) * k β) := by ring
    constructor
    · intro hab
      have : 0 < k' (e l) * k α * (k β * k β) := by rw [e1]; exact mul_pos hlast hab
      exact pos_of_mul_pos_left this hβ2.le
    · intro hab
      have : 0 < k α * k β * (k' (e l) * k' (e l)) := by rw [e2]; exact mul_pos hab hlast
      exact pos_of_mul_pos_left this hk2.le

end Zeros

/-! ### Consequences of the hypotheses -/

namespace Hypotheses

variable {μ : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {D D₀ D₁ : ℝ}

private theorem continuousOn_left (h : Hypotheses μ d D D₀ D₁) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun S ↦ μ S x) (Ici 0) := fun S hS ↦
  (hasDerivAt_left (h.differentiableAt_growth S x hS hx)).continuousAt.continuousWithinAt

private theorem strictMonoOn_left (h : Hypotheses μ d D D₀ D₁) {x : ℝ} (hx : 0 ≤ x) :
    StrictMonoOn (fun S ↦ μ S x) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (h.continuousOn_left hx) fun S hS ↦ by
    rw [interior_Ici] at hS
    exact h.deriv_growth_left_pos S x hS hx

private theorem continuousOn_removal (h : Hypotheses μ d D D₀ D₁) : ContinuousOn d (Ici 0) :=
  fun x hx ↦ (h.differentiableAt_removal x hx).continuousAt.continuousWithinAt

private theorem strictAntiOn_removal (h : Hypotheses μ d D D₀ D₁) : StrictAntiOn d (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) h.continuousOn_removal fun x hx ↦ by
    rw [interior_Ici] at hx
    exact h.deriv_removal_neg x hx.le

private theorem hasDerivAt_mul_removal (h : Hypotheses μ d D D₀ D₁) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x ↦ x * d x) (d x + x * deriv d x) x := by
  have := (hasDerivAt_id' x).fun_mul (h.differentiableAt_removal x hx).hasDerivAt
  simpa only [one_mul] using this

private theorem strictMonoOn_mul_removal (h : Hypotheses μ d D D₀ D₁) :
    StrictMonoOn (fun x ↦ x * d x) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x hx ↦ (h.hasDerivAt_mul_removal hx).continuousAt.continuousWithinAt) fun x hx ↦ by
    rw [interior_Ici] at hx
    rw [(h.hasDerivAt_mul_removal hx.le).deriv]
    exact h.deriv_mul_removal_pos x hx.le

private theorem removal_pos (h : Hypotheses μ d D D₀ D₁) {x : ℝ} (hx : 0 ≤ x) : 0 < d x := by
  have h1 := h.deriv_mul_removal_pos x hx
  have h2 := h.deriv_removal_neg x hx
  nlinarith

private theorem removal_zero_pos (h : Hypotheses μ d D D₀ D₁) : 0 < D₀ :=
  h.removal_zero ▸ h.removal_pos le_rfl

private theorem dilution_pos (h : Hypotheses μ d D D₀ D₁) : 0 < D :=
  h.removal_zero_pos.trans_le h.le_dilution

private theorem removal_le (h : Hypotheses μ d D D₀ D₁) {x : ℝ} (hx : 0 ≤ x) : d x ≤ D₀ :=
  h.removal_zero ▸ h.strictAntiOn_removal.antitoneOn (mem_Ici.2 le_rfl) hx hx

private theorem le_removal (h : Hypotheses μ d D D₀ D₁) {x : ℝ} (hx : 0 ≤ x) : D₁ ≤ d x :=
  le_of_tendsto h.tendsto_removal (eventually_atTop.2 ⟨x, fun _ hy ↦
    h.strictAntiOn_removal.antitoneOn hx (hx.trans hy) hy⟩)

private theorem growth_pos (h : Hypotheses μ d D D₀ D₁) {S x : ℝ} (hS : 0 < S) (hx : 0 ≤ x) :
    0 < μ S x := by
  have : μ 0 x < μ S x := h.strictMonoOn_left hx (mem_Ici.2 le_rfl) hS.le hS
  rwa [h.growth_zero x hx] at this

end Hypotheses

/-! ### Break-even levels -/

private theorem IsBreakEven.nonneg {h : ℝ → ℝ} {c : ℝ} {l : EReal} (hl : IsBreakEven h c l) :
    (0 : EReal) ≤ l := by
  rcases hl with ⟨s, hs, -, -, rfl⟩ | ⟨rfl, -⟩
  · exact EReal.coe_nonneg.2 hs
  · exact le_top

private theorem IsBreakEven.lt_of_lt {h : ℝ → ℝ} {c : ℝ} {l : EReal} (hl : IsBreakEven h c l)
    (hmono : StrictMonoOn h (Ici 0)) (hcont : ContinuousOn h (Ici 0)) (h0 : h 0 < c) {S : ℝ}
    (hS : 0 ≤ S) (hSl : (S : EReal) < l) : h S < c := by
  rcases hl with ⟨s, hs, hsc, -, rfl⟩ | ⟨rfl, hne⟩
  · rw [EReal.coe_lt_coe_iff] at hSl
    exact hsc ▸ hmono hS hs hSl
  · by_contra hle
    push Not at hle
    have hlt : c < h S := lt_of_le_of_ne hle fun e ↦ hne S hS e.symm
    obtain ⟨r, hr, hrc⟩ := intermediate_value_Ioo hS (hcont.mono Icc_subset_Ici_self) ⟨h0, hlt⟩
    exact hne r hr.1.le hrc

private theorem IsBreakEven.gt_of_gt {h : ℝ → ℝ} {c : ℝ} {l : EReal} (hl : IsBreakEven h c l)
    (hmono : StrictMonoOn h (Ici 0)) {S : ℝ} (hS : 0 ≤ S) (hlS : l < (S : EReal)) : c < h S := by
  rcases hl with ⟨s, hs, hsc, -, rfl⟩ | ⟨rfl, -⟩
  · rw [EReal.coe_lt_coe_iff] at hlS
    exact hsc ▸ hmono hs hS hlS
  · exact absurd hlS (not_lt.2 le_top)

private theorem IsBreakEven.exists_eq_of_lt {h : ℝ → ℝ} {c : ℝ} {l m : EReal}
    (hl : IsBreakEven h c l) (hlm : l < m) : ∃ s : ℝ, 0 ≤ s ∧ h s = c ∧ l = s := by
  rcases hl with ⟨s, hs, hsc, -, rfl⟩ | ⟨rfl, -⟩
  · exact ⟨s, hs, hsc, rfl⟩
  · exact absurd hlm (not_lt.2 le_top)

/-! ### Equilibria of the reduced model -/

/-- `γ(x) = Sin - x d(x) / D`, with a quotient by `0` read as `0`. -/
private noncomputable def substrateOf (d : ℝ → ℝ) (D Sin x : ℝ) : ℝ := Sin - x * d x / D

/-- `k(x) = μ(γ(x), x) - d(x)`, the excess of growth over removal at `S = γ(x)`. -/
private noncomputable def excess (μ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (D Sin x : ℝ) : ℝ :=
  μ (substrateOf d D Sin x) x - d x

/-- `k'(x) = -(d(x) + x d'(x)) / D · ∂_Sμ(γ(x), x) + ∂_xμ(γ(x), x) - d'(x)`, with missing
derivatives and quotients by `0` read as `0`. -/
private noncomputable def excessDeriv (μ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (D Sin x : ℝ) : ℝ :=
  -(d x + x * deriv d x) / D * deriv (fun S ↦ μ S x) (substrateOf d D Sin x) +
    deriv (μ (substrateOf d D Sin x)) x - deriv d x

section Equilibria

variable {μ : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {D Sin D₀ D₁ : ℝ}

private theorem isPositiveEquilibrium_iff_excess (h : Hypotheses μ d D D₀ D₁) {y : ℝ × ℝ} :
    IsPositiveEquilibrium μ d D Sin y ↔ 0 < y.2 ∧ y.1 = substrateOf d D Sin y.2 ∧
      0 ≤ substrateOf d D Sin y.2 ∧ excess μ d D Sin y.2 = 0 := by
  obtain ⟨S, x⟩ := y
  have hD := h.dilution_pos
  simp only [IsPositiveEquilibrium, reducedField, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    excess, substrateOf]
  constructor
  · rintro ⟨hS, hx, h1, h2⟩
    have hμ : μ S x = d x := by
      have := mul_eq_zero.1 h2
      rcases this with h | h
      · linarith
      · exact absurd h hx.ne'
    have hSeq : S = Sin - x * d x / D := by
      field_simp
      rw [hμ] at h1
      linarith
    refine ⟨hx, hSeq, hSeq ▸ hS, ?_⟩
    rw [← hSeq, hμ, sub_self]
  · rintro ⟨hx, hSeq, hS, hk⟩
    rw [← hSeq] at hS hk
    have hμ : μ S x = d x := by linarith
    refine ⟨hS, hx, ?_, by rw [hμ, sub_self, zero_mul]⟩
    rw [hμ, hSeq]
    field_simp
    ring

private theorem hasDerivAt_substrateOf (h : Hypotheses μ d D D₀ D₁) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x ↦ substrateOf d D Sin x) (-(d x + x * deriv d x) / D) x := by
  have := ((h.hasDerivAt_mul_removal hx).div_const D).const_sub Sin
  simpa only [substrateOf, neg_div] using this

private theorem hasDerivAt_excess (h : Hypotheses μ d D D₀ D₁) {x : ℝ} (hx : 0 ≤ x)
    (hγ : 0 ≤ substrateOf d D Sin x) :
    HasDerivAt (fun x ↦ excess μ d D Sin x) (excessDeriv μ d D Sin x) x :=
  (hasDerivAt_comp (hasDerivAt_substrateOf h hx)
    (h.differentiableAt_growth _ _ hγ hx)).sub (h.differentiableAt_removal x hx).hasDerivAt

private theorem excess_zero (h : Hypotheses μ d D D₀ D₁) :
    excess μ d D Sin 0 = μ Sin 0 - D₀ := by
  simp [excess, substrateOf, h.removal_zero]

/-- Under H0–H2 with `D₁ > 0` and `Sin > 0`, there is `xm > 0` such that `γ` is positive on
`[0, xm)`, zero at `xm` and negative on `(xm, ∞)`. -/
private theorem exists_substrateOf_eq_zero (h : Hypotheses μ d D D₀ D₁) (hD₁ : 0 < D₁)
    (hSin : 0 < Sin) :
    ∃ xm, 0 < xm ∧ substrateOf d D Sin xm = 0 ∧ (∀ x, 0 ≤ x → x < xm → 0 < substrateOf d D Sin x) ∧
      ∀ x, xm < x → substrateOf d D Sin x < 0 := by
  have hD := h.dilution_pos
  set X := D * Sin / D₁ + 1 with hX
  have hX0 : 0 < X := by positivity
  have hcont : ContinuousOn (fun x ↦ x * d x) (Icc 0 X) := fun x hx ↦
    (h.hasDerivAt_mul_removal hx.1).continuousAt.continuousWithinAt
  have hXv : D * Sin < X * d X := by
    have h1 : D₁ ≤ d X := h.le_removal hX0.le
    have h2 : X * D₁ = D * Sin + D₁ := by rw [hX]; field_simp
    nlinarith
  have h0v : (0 : ℝ) * d 0 < D * Sin := by rw [zero_mul]; positivity
  obtain ⟨xm, hxm, hxmv⟩ := intermediate_value_Ioo hX0.le hcont ⟨h0v, hXv⟩
  have hmono := h.strictMonoOn_mul_removal
  refine ⟨xm, hxm.1, ?_, fun x hx hxlt ↦ ?_, fun x hxgt ↦ ?_⟩
  · simp only [substrateOf]
    rw [show xm * d xm = D * Sin from hxmv]
    field_simp
    ring
  · have : x * d x < xm * d xm := hmono hx hxm.1.le hxlt
    simp only [substrateOf, sub_pos]
    rw [div_lt_iff₀ hD]
    simp only at hxmv
    nlinarith
  · have : xm * d xm < x * d x := hmono hxm.1.le (hxm.1.le.trans hxgt.le) hxgt
    simp only [substrateOf, sub_neg]
    rw [lt_div_iff₀ hD]
    simp only at hxmv
    nlinarith

/-- Under H0–H2, at `(γ(x), x)` with `x > 0`, `γ(x) > 0` and `k(x) = 0`, the Jacobian matrix
has trace `< 0`, determinant `-D x k'(x)` and `4 det < trace²`. -/
private theorem jacobian_facts (h : Hypotheses μ d D D₀ D₁) {x : ℝ} (hx : 0 < x)
    (hγ : 0 < substrateOf d D Sin x) (hk : excess μ d D Sin x = 0) :
    (reducedJacobian μ d D (substrateOf d D Sin x, x)).trace < 0 ∧
      (reducedJacobian μ d D (substrateOf d D Sin x, x)).det =
        -D * x * excessDeriv μ d D Sin x ∧
      4 * (reducedJacobian μ d D (substrateOf d D Sin x, x)).det <
        (reducedJacobian μ d D (substrateOf d D Sin x, x)).trace ^ 2 := by
  set S := substrateOf d D Sin x with hS
  have hD := h.dilution_pos
  have hμ : μ S x = d x := by simp only [excess] at hk; linarith
  have hA : 0 < deriv (fun S ↦ μ S x) S := h.deriv_growth_left_pos S x hγ hx.le
  have hB : deriv (μ S) x < 0 := h.deriv_growth_right_neg S x hγ hx.le
  have hd' : deriv d x < 0 := h.deriv_removal_neg x hx.le
  have hc : 0 < d x + x * deriv d x := h.deriv_mul_removal_pos x hx.le
  have hdD : d x ≤ D := (h.removal_le hx.le).trans h.le_dilution
  simp only [reducedJacobian, Matrix.trace_fin_two_of, Matrix.det_fin_two_of, excessDeriv, ← hS,
    hμ]
  set a := deriv (fun S ↦ μ S x) S
  set b := deriv (μ S) x
  set e := deriv d x
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_pos hx hA, mul_pos hx (neg_pos.2 hB)]
  · field_simp
    ring
  · have hxa : 0 < x * a := mul_pos hx hA
    have hcD : d x + x * e < D := by nlinarith [mul_neg_of_pos_of_neg hx hd']
    nlinarith [sq_nonneg (D - x * a + (x * b - x * e)), mul_pos hxa (sub_pos.2 hcD)]

private theorem linearType_of_excessDeriv (h : Hypotheses μ d D D₀ D₁) {x : ℝ} (hx : 0 < x)
    (hγ : 0 < substrateOf d D Sin x) (hk : excess μ d D Sin x = 0) :
    (excessDeriv μ d D Sin x < 0 →
      linearType (reducedJacobian μ d D (substrateOf d D Sin x, x)).trace
        (reducedJacobian μ d D (substrateOf d D Sin x, x)).det = .stableNode ∧
      0 < (reducedJacobian μ d D (substrateOf d D Sin x, x)).det) ∧
    (0 < excessDeriv μ d D Sin x →
      linearType (reducedJacobian μ d D (substrateOf d D Sin x, x)).trace
        (reducedJacobian μ d D (substrateOf d D Sin x, x)).det = .saddle) := by
  obtain ⟨htr, hdet, hdisc⟩ := jacobian_facts h hx hγ hk
  have hD := h.dilution_pos
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · have hdetpos : 0 < (reducedJacobian μ d D (substrateOf d D Sin x, x)).det := by
      rw [hdet]
      have : 0 < D * x * -excessDeriv μ d D Sin x := by
        have := neg_pos.2 hneg
        positivity
      linarith
    exact ⟨MathlibExt.Biology.Dynamics.PlanarStability.linearType_eq_stableNode_iff.2
      ⟨hdetpos, htr, hdisc.le⟩, hdetpos⟩
  · apply MathlibExt.Biology.Dynamics.PlanarStability.linearType_eq_saddle_iff.2
    rw [hdet]
    have : 0 < D * x * excessDeriv μ d D Sin x := by positivity
    linarith

/-- A zero of the reduced field at which `μ` and `d` are differentiable and the Jacobian matrix
has negative trace and positive determinant is locally exponentially stable. -/
private theorem isLocallyExponentiallyStable_of {y : ℝ × ℝ}
    (hμ : DifferentiableAt ℝ (Function.uncurry μ) y) (hd : DifferentiableAt ℝ d y.2)
    (hF : reducedField μ d D Sin y = 0) (htr : (reducedJacobian μ d D y).trace < 0)
    (hdet : 0 < (reducedJacobian μ d D y).det) :
    IsLocallyExponentiallyStable (reducedField μ d D Sin) y := by
  obtain ⟨L, hL, hLapp⟩ := hasFDerivAt_reducedField (D := D) (Sin := Sin) hμ hd
  have hH := (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos
    _).2 ⟨htr, hdet⟩
  rw [Matrix.eta_fin_two (reducedJacobian μ d D y)] at hH
  exact MathlibExt.Analysis.ODE.PlanarLinearization.isLocallyExponentiallyStable_of_hasFDerivAt
    hF hL hLapp hH

end Equilibria

/-! ### The one-species reduced model -/

section OneSpecies

variable {μ : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {D Sin D₀ D₁ : ℝ}

/-- Under H0–H2, if `S ≥ 0` and `∂_xμ(S, x) < d'(x)` for `x ≥ 0`, then `x ↦ μ(S, x) - d(x)`
is strictly decreasing on `[0, ∞)`. -/
private theorem strictAntiOn_growth_sub (h : Hypotheses μ d D D₀ D₁) {S : ℝ} (hS : 0 ≤ S)
    (hH : ∀ x, 0 ≤ x → deriv (μ S) x < deriv d x) :
    StrictAntiOn (fun x ↦ μ S x - d x) (Ici 0) := by
  have hd : ∀ x, 0 ≤ x → HasDerivAt (fun x ↦ μ S x - d x) (deriv (μ S) x - deriv d x) x :=
    fun x hx ↦ ((hasDerivAt_right (h.differentiableAt_growth S x hS hx)).differentiableAt
      |>.hasDerivAt).sub (h.differentiableAt_removal x hx).hasDerivAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hd x hx.le).deriv]
  exact sub_neg.2 (hH x hx.le)

/-- Under H0–H2, if `s₀ ≥ 0`, `μ(s₀, 0) = D₀` and `∂_xμ(s₀, x) < d'(x)` for `x ≥ 0`, then
`μ(S, x) < d(x)` for `0 ≤ S < s₀` and `x ≥ 0`. -/
private theorem growth_lt_removal (h : Hypotheses μ d D D₀ D₁) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hfs₀ : μ s₀ 0 = D₀) (hH : ∀ x, 0 ≤ x → deriv (μ s₀) x < deriv d x) {S x : ℝ} (hS : 0 ≤ S)
    (hSs : S < s₀) (hx : 0 ≤ x) : μ S x < d x := by
  have h1 : μ S x < μ s₀ x := h.strictMonoOn_left hx hS hs₀ hSs
  have h2 : μ s₀ x - d x ≤ μ s₀ 0 - d 0 :=
    (strictAntiOn_growth_sub h hs₀ hH).antitoneOn (mem_Ici.2 le_rfl) hx hx
  rw [hfs₀, h.removal_zero, sub_self] at h2
  linarith

/-- Under H0–H2, let `g(S)` be the limit of `μ(S, x)` as `x → ∞` for `S ≥ 0`, and let
`0 ≤ s₀ < s₁` with `g(s₁) = D₁` and `∂ₓμ(S, x) < d'(x)` for `s₀ ≤ S < s₁` and `x ≥ 0`. Then
`x ↦ μ(s₁, x) - d(x)` is antitone and nonnegative on `[0, ∞)`. -/
private theorem growth_sub_nonneg (h : Hypotheses μ d D D₀ D₁) {g : ℝ → ℝ}
    (hg : ∀ S, 0 ≤ S → Tendsto (μ S) atTop (𝓝 (g S))) {s₀ s₁ : ℝ} (hs₀ : 0 ≤ s₀) (h01 : s₀ < s₁)
    (hgs₁ : g s₁ = D₁) (hH : ∀ S, s₀ ≤ S → S < s₁ → ∀ x, 0 ≤ x → deriv (μ S) x < deriv d x) :
    AntitoneOn (fun x ↦ μ s₁ x - d x) (Ici 0) ∧ ∀ x, 0 ≤ x → 0 ≤ μ s₁ x - d x := by
  have hs₁ : 0 ≤ s₁ := hs₀.trans h01.le
  have hanti : AntitoneOn (fun x ↦ μ s₁ x - d x) (Ici 0) := by
    intro x hx y hy hxy
    have hcont : ∀ z, 0 ≤ z → Tendsto (fun S ↦ μ S z - d z) (𝓝[<] s₁) (𝓝 (μ s₁ z - d z)) := by
      intro z hz
      have := (hasDerivAt_left (h.differentiableAt_growth s₁ z hs₁ hz)).continuousAt
      exact (this.tendsto.sub_const (d z)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto (hcont y hy) (hcont x hx) ?_
    filter_upwards [Ioo_mem_nhdsLT h01] with S hS
    exact (strictAntiOn_growth_sub h (hs₀.trans hS.1.le) (hH S hS.1.le hS.2)).antitoneOn hx hy hxy
  refine ⟨hanti, fun x hx ↦ ?_⟩
  have hlim : Tendsto (fun y ↦ μ s₁ y - d y) atTop (𝓝 0) := by
    have := (hg s₁ hs₁).sub h.tendsto_removal
    rwa [hgs₁, sub_self] at this
  refine le_of_tendsto hlim (eventually_atTop.2 ⟨x, fun y hy ↦ ?_⟩)
  exact hanti hx (hx.trans hy) hy

/-- Under H0–H2, let `g(S)` be the limit of `μ(S, x)` as `x → ∞` for `S ≥ 0`, let `ℓ₀` and
`ℓ₁` be the break-even levels of `μ(·, 0)` at `D₀` and of `g` at `D₁`, with `ℓ₀ < ℓ₁`, and
assume `∂_xμ(S, x) < d'(x)` for real `S` with `ℓ₀ ≤ S < ℓ₁` and `x ≥ 0`. Then `k'(x) < 0` at
every `x > 0` with `γ(x) > 0` and `k(x) = 0`. -/
private theorem excessDeriv_neg (h : Hypotheses μ d D D₀ D₁) {g : ℝ → ℝ}
    (hg : ∀ S, 0 ≤ S → Tendsto (μ S) atTop (𝓝 (g S))) {ℓ₀ ℓ₁ : EReal}
    (hℓ₀ : IsBreakEven (fun S ↦ μ S 0) D₀ ℓ₀) (hℓ₁ : IsBreakEven g D₁ ℓ₁)
    (hH3 : ∀ S : ℝ, ℓ₀ ≤ S → (S : EReal) < ℓ₁ → ∀ x, 0 ≤ x → deriv (μ S) x < deriv d x)
    (hℓ01 : ℓ₀ < ℓ₁) {x : ℝ} (hx : 0 < x) (hγ : 0 < substrateOf d D Sin x)
    (hk : excess μ d D Sin x = 0) : excessDeriv μ d D Sin x < 0 := by
  set S := substrateOf d D Sin x with hS
  have hμ : μ S x = d x := by simp only [excess, ← hS] at hk; linarith
  obtain ⟨s₀, hs₀, hfs₀, rfl⟩ := hℓ₀.exists_eq_of_lt hℓ01
  have hH0 : ∀ z, 0 ≤ z → deriv (μ s₀) z < deriv d z := hH3 s₀ le_rfl hℓ01
  have hs₀S : s₀ ≤ S := by
    by_contra hlt
    push Not at hlt
    have := growth_lt_removal h hs₀ hfs₀ hH0 hγ.le hlt hx.le
    linarith
  have hB : deriv (μ S) x - deriv d x ≤ 0 := by
    by_cases hS1 : (S : EReal) < ℓ₁
    · exact (sub_neg.2 (hH3 S (EReal.coe_le_coe_iff.2 hs₀S) hS1 x hx.le)).le
    · push Not at hS1
      obtain ⟨s₁, hs₁, hgs₁, hl1⟩ := hℓ₁.exists_eq_of_lt (hS1.trans_lt (EReal.coe_lt_top S))
      subst hl1
      rw [EReal.coe_le_coe_iff] at hS1
      have h01 : s₀ < s₁ := EReal.coe_lt_coe_iff.1 hℓ01
      obtain ⟨hanti, hnonneg⟩ := growth_sub_nonneg h hg hs₀ h01 hgs₁ fun S' hS'0 hS'1 ↦
        hH3 S' (EReal.coe_le_coe_iff.2 hS'0) (EReal.coe_lt_coe_iff.2 hS'1)
      have hSeq : S = s₁ := by
        by_contra hne
        have hlt : s₁ < S := lt_of_le_of_ne hS1 (Ne.symm hne)
        have : μ s₁ x < μ S x := h.strictMonoOn_left hx.le hs₁ hγ.le hlt
        have := hnonneg x hx.le
        linarith
      rw [hSeq]
      have hd : HasDerivAt (fun z ↦ μ s₁ z - d z) (deriv (μ s₁) x - deriv d x) x :=
        ((hasDerivAt_right (h.differentiableAt_growth s₁ x hs₁ hx.le)).differentiableAt
          |>.hasDerivAt).sub (h.differentiableAt_removal x hx.le).hasDerivAt
      have hacc : AccPt x (𝓟 (Ici 0)) := by
        rw [accPt_principal_iff_nhdsWithin]
        exact (nhdsGT_neBot x).mono (nhdsWithin_mono x fun y hy ↦
          ⟨mem_Ici.2 (hx.le.trans (le_of_lt hy)), ne_of_gt hy⟩)
      exact hd.hasDerivWithinAt.nonpos_of_antitoneOn hacc hanti
  have hA : 0 < deriv (fun S ↦ μ S x) S := h.deriv_growth_left_pos S x hγ hx.le
  have hc : 0 < d x + x * deriv d x := h.deriv_mul_removal_pos x hx.le
  have hD := h.dilution_pos
  have hpos : 0 < (d x + x * deriv d x) / D * deriv (fun S ↦ μ S x) S := by positivity
  simp only [excessDeriv, ← hS, neg_div, neg_mul]
  linarith

/-- Under H0–H2, let `g(S)` be the limit of `μ(S, x)` as `x → ∞` for `S ≥ 0`. If the
break-even levels `ℓ₀` of `μ(·, 0)` at `D₀` and `ℓ₁` of `g` at `D₁` satisfy `ℓ₀ < ℓ₁`, then
`D₁ > 0`. -/
private theorem removalLimit_pos (h : Hypotheses μ d D D₀ D₁) {g : ℝ → ℝ}
    (hg : ∀ S, 0 ≤ S → Tendsto (μ S) atTop (𝓝 (g S))) {ℓ₀ ℓ₁ : EReal}
    (hℓ₀ : IsBreakEven (fun S ↦ μ S 0) D₀ ℓ₀) (hℓ₁ : IsBreakEven g D₁ ℓ₁) (hℓ01 : ℓ₀ < ℓ₁) :
    0 < D₁ := by
  have hD₁ : 0 ≤ D₁ := ge_of_tendsto h.tendsto_removal
    (eventually_atTop.2 ⟨0, fun x hx ↦ (h.removal_pos hx).le⟩)
  rcases eq_or_lt_of_le hD₁ with h0 | h0
  · exfalso
    have hg0 : g 0 = 0 := by
      have h1 : Tendsto (μ 0) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_atTop.2 ⟨0, fun x hx ↦ (h.growth_zero x hx).symm⟩)
      exact tendsto_nhds_unique (hg 0 le_rfl) h1
    rcases hℓ₁ with ⟨s₁, hs₁, -, hleast, rfl⟩ | ⟨rfl, hne⟩
    · rcases eq_or_lt_of_le hs₁ with rfl | hpos
      · have := hℓ₀.nonneg
        exact absurd hℓ01 (not_lt.2 (by simpa using this))
      · exact hleast 0 le_rfl hpos (hg0.trans h0)
    · exact hne 0 le_rfl (hg0.trans h0)
  · exact h0

/-- Under H0–H2 with `D₁ > 0`, `Sin > 0` and `μ(Sin, 0) ≠ D₀`, assume `k'(x) ≠ 0` at every
`x > 0` with `γ(x) > 0` and `k(x) = 0`. Then the positive equilibria are the points
`(γ(e i), e i)` for a strictly increasing `e : Fin n → ℝ` with `e i > 0`, `γ(e i) > 0` and
`k(e i) = 0`; `k'(e i)` has the sign of `μ(Sin, 0) - D₀` exactly for odd `i`; and `n` is even
exactly when `μ(Sin, 0) < D₀`. -/
private theorem positiveEquilibria_enum (h : Hypotheses μ d D D₀ D₁) (hD₁ : 0 < D₁)
    (hSin : 0 < Sin) (hk0 : μ Sin 0 ≠ D₀)
    (hnd : ∀ x, 0 < x → 0 < substrateOf d D Sin x → excess μ d D Sin x = 0 →
      excessDeriv μ d D Sin x ≠ 0) :
    ∃ n : ℕ, ∃ e : Fin n → ℝ, StrictMono e ∧
      (∀ y, IsPositiveEquilibrium μ d D Sin y ↔ ∃ i, y = (substrateOf d D Sin (e i), e i)) ∧
      (∀ i, 0 < e i ∧ 0 < substrateOf d D Sin (e i) ∧ excess μ d D Sin (e i) = 0) ∧
      (∀ i, (0 < excessDeriv μ d D Sin (e i) * (μ Sin 0 - D₀) ↔ Odd (i : ℕ))) ∧
      (μ Sin 0 - D₀ < 0 ↔ Even n) := by
  obtain ⟨xm, hxm, hγxm, hγpos, hγneg⟩ := exists_substrateOf_eq_zero h hD₁ hSin
  have hkxm : excess μ d D Sin xm < 0 := by
    have := h.removal_pos hxm.le
    simp only [excess, hγxm, h.growth_zero xm hxm.le]
    linarith
  have hγIcc : ∀ x ∈ Icc 0 xm, 0 ≤ substrateOf d D Sin x := fun x hx ↦
    (eq_or_lt_of_le hx.2).elim (fun e ↦ e ▸ hγxm.ge) fun hlt ↦ (hγpos x hx.1 hlt).le
  have hcont : ContinuousOn (fun x ↦ excess μ d D Sin x) (Icc 0 xm) := fun x hx ↦
    (hasDerivAt_excess h hx.1 (hγIcc x hx)).continuousAt.continuousWithinAt
  have hk0' : excess μ d D Sin 0 ≠ 0 := by rw [excess_zero h]; exact sub_ne_zero.2 hk0
  obtain ⟨n, e, hmono, hrange, hsign, hpar⟩ := simple_zeros hxm hcont hk0' hkxm.ne
    (fun z hz hkz ↦ ⟨hasDerivAt_excess h hz.1.le (hγpos z hz.1.le hz.2).le,
      hnd z hz.1 (hγpos z hz.1.le hz.2) hkz⟩)
  have hfacts : ∀ i, 0 < e i ∧ 0 < substrateOf d D Sin (e i) ∧ excess μ d D Sin (e i) = 0 := by
    intro i
    obtain ⟨hI, hk⟩ := (hrange (e i)).2 ⟨i, rfl⟩
    exact ⟨hI.1, hγpos _ hI.1.le hI.2, hk⟩
  refine ⟨n, e, hmono, fun y ↦ ?_, hfacts, fun i ↦ ?_, ?_⟩
  · rw [isPositiveEquilibrium_iff_excess h]
    constructor
    · rintro ⟨hx, hS, hγ, hk⟩
      have hlt : y.2 < xm := by
        rcases lt_trichotomy y.2 xm with hlt | heq | hgt
        · exact hlt
        · rw [heq] at hk; exact absurd hk hkxm.ne
        · exact absurd hγ (not_le.2 (hγneg _ hgt))
      obtain ⟨i, hi⟩ := (hrange y.2).1 ⟨⟨hx, hlt⟩, hk⟩
      exact ⟨i, Prod.ext (by rw [hS, hi]) hi.symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨hx, hγ, hk⟩ := hfacts i
      exact ⟨hx, rfl, hγ.le, hk⟩
  · rw [← excess_zero h]; exact hsign i
  · rw [← hpar, excess_zero h]
    constructor
    · intro hneg; exact mul_pos_of_neg_of_neg (by rw [excess_zero h] at *; linarith) hkxm
    · intro hpos
      by_contra hnn
      push Not at hnn
      nlinarith

/-- **Washout of the one-species reduced model.** Let $\mu(S, x)$ be a growth rate and $d(x)$ a
removal rate, for a substrate concentration $S$ and a biomass $x$, let $D$ be a dilution rate,
$S_{in}$ an input substrate concentration and $D_0$, $D_1$ real numbers, and consider the reduced
chemostat $\dot S = D(S_{in} - S) - \mu(S, x)x$, $\dot x = (\mu(S, x) - d(x))x$. Assume the
hypotheses H0–H2: $\mu$, as a function of $(S, x)$, is differentiable at every point with $S \ge 0$
and $x \ge 0$, and $d$ at every $x \ge 0$; $\mu(0, x) = 0$ for $x \ge 0$; $\partial_S\mu(S, x) > 0$
and $\partial_x\mu(S, x) < 0$ for $S > 0$ and $x \ge 0$; $d(0) = D_0 \le D$ and $d(x) \to D_1$ as
$x \to \infty$; and $d'(x) < 0 < d(x) + x\,d'(x)$ for $x \ge 0$. Let $\ell_0$ be the break-even
level of $f(S) = \mu(S, 0)$ at $D_0$, an extended real: the least $s \ge 0$ with $f(s) = D_0$, or
$+\infty$ if there is none.

Then the washout $E_0 = (S_{in}, 0)$ is an equilibrium. Let $J$ be the Jacobian matrix of the
right-hand side at $E_0$. If $\ell_0 < S_{in}$, $E_0$ is a saddle: $\det J < 0$. If
$0 \le S_{in} < \ell_0$ (including $\ell_0 = +\infty$), $E_0$ is a stable node, $\det J > 0$,
$\operatorname{tr} J < 0$ and $(\operatorname{tr} J)^2 \ge 4 \det J$, and it is locally
exponentially stable: there are $r, C, \alpha > 0$ such that every forward solution $z$ with
$\|z(0) - E_0\| < r$ satisfies $\|z(t) - E_0\| \le C e^{-\alpha t}\|z(0) - E_0\|$ for all $t \ge 0$.
A forward solution is a curve $z$ whose derivative at every time $t \ge 0$, two-sided, is the
right-hand side at $z(t)$; the norm is the maximum norm on $(S, x)$; nothing is claimed about
whether forward solutions exist.

Source: [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the chemostat model with
flocculation* (§4.2, Proposition 4.4, p. 10)][fekihsalem2011flocculation] (not read; unverified),
which states it there under H0–H4, for $\lambda_0 = f^{-1}(D_0)$; the condition $0 \le S_{in}$ in
the stable-node part is added here, since H0–H2 constrain $\mu$ only for $S \ge 0$. -/
theorem washout_linearType (h : Hypotheses μ d D D₀ D₁) {ℓ₀ : EReal}
    (hℓ₀ : IsBreakEven (fun S ↦ μ S 0) D₀ ℓ₀) :
    reducedField μ d D Sin (Sin, 0) = 0 ∧
      (ℓ₀ < Sin → linearType (reducedJacobian μ d D (Sin, 0)).trace
        (reducedJacobian μ d D (Sin, 0)).det = .saddle) ∧
      (0 ≤ Sin → (Sin : EReal) < ℓ₀ →
        linearType (reducedJacobian μ d D (Sin, 0)).trace (reducedJacobian μ d D (Sin, 0)).det =
          .stableNode ∧ IsLocallyExponentiallyStable (reducedField μ d D Sin) (Sin, 0)) := by
  have hD := h.dilution_pos
  have hF : reducedField μ d D Sin (Sin, 0) = 0 := by simp [reducedField]
  have hJ : reducedJacobian μ d D (Sin, 0) = !![-D, -μ Sin 0; 0, μ Sin 0 - D₀] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reducedJacobian, h.removal_zero]
  have htri := MathlibExt.Biology.Dynamics.PlanarStability.linearType_of_triangular
    (M := reducedJacobian μ d D (Sin, 0)) (Or.inr (by rw [hJ]; simp))
  have hmono := h.strictMonoOn_left (x := 0) le_rfl
  refine ⟨hF, fun hlt ↦ ?_, fun hSin hlt ↦ ?_⟩
  · have hSin : 0 ≤ Sin := EReal.coe_nonneg.1 (hℓ₀.nonneg.trans hlt.le)
    have hf : D₀ < μ Sin 0 := hℓ₀.gt_of_gt hmono hSin hlt
    apply htri.2.2.1
    rw [hJ]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    nlinarith
  · have hf : μ Sin 0 < D₀ := hℓ₀.lt_of_lt hmono (h.continuousOn_left le_rfl)
      (by rw [h.growth_zero 0 le_rfl]; exact h.removal_zero_pos) hSin hlt
    have h00 : reducedJacobian μ d D (Sin, 0) 0 0 < 0 := by rw [hJ]; simp; linarith
    have h11 : reducedJacobian μ d D (Sin, 0) 1 1 < 0 := by rw [hJ]; simp; linarith
    refine ⟨htri.1 h00 h11, isLocallyExponentiallyStable_of
      (h.differentiableAt_growth Sin 0 hSin le_rfl) (h.differentiableAt_removal 0 le_rfl) hF ?_ ?_⟩
    · rw [hJ, Matrix.trace_fin_two_of]; linarith
    · rw [hJ, Matrix.det_fin_two_of]; nlinarith

/-- **A unique, stable positive equilibrium.** Let $\mu(S, x)$ be a growth rate and $d(x)$ a removal
rate, for a substrate concentration $S$ and a biomass $x$, let $D$ be a dilution rate, $S_{in}$ an
input substrate concentration and $D_0$, $D_1$ real numbers, and consider the reduced chemostat
$\dot S = D(S_{in} - S) - \mu(S, x)x$, $\dot x = (\mu(S, x) - d(x))x$. Assume the hypotheses H0–H2:
$\mu$, as a function of $(S, x)$, is differentiable at every point with $S \ge 0$ and $x \ge 0$, and
$d$ at every $x \ge 0$; $\mu(0, x) = 0$ for $x \ge 0$; $\partial_S\mu(S, x) > 0$ and
$\partial_x\mu(S, x) < 0$ for $S > 0$ and $x \ge 0$; $d(0) = D_0 \le D$ and $d(x) \to D_1$ as
$x \to \infty$; and $d'(x) < 0 < d(x) + x\,d'(x)$ for $x \ge 0$. Let $g(S)$ be the limit of
$\mu(S, x)$ as $x \to \infty$, for each $S \ge 0$, and let $\ell_0$ and $\ell_1$ be the break-even
levels of $f(S) = \mu(S, 0)$ at $D_0$ and of $g$ at $D_1$, extended reals: the least $s \ge 0$ with
$f(s) = D_0$ (respectively $g(s) = D_1$), or $+\infty$ if there is none. Assume H3:
$d'(x) > \partial_x\mu(S, x)$ for every real $S$ with $\ell_0 \le S < \ell_1$ and every $x \ge 0$.

If $\ell_0 < \min(\ell_1, S_{in})$, there is exactly one positive equilibrium $E$, an equilibrium
$(S, x)$ with $S \ge 0$ and $x > 0$. It is a stable node: the Jacobian matrix $J$ of the right-hand
side at $E$ has $\det J > 0$, $\operatorname{tr} J < 0$ and $(\operatorname{tr} J)^2 \ge 4 \det J$.
And it is locally exponentially stable: there are $r, C, \alpha > 0$ such that every forward
solution $z$ with $\|z(0) - E\| < r$ satisfies $\|z(t) - E\| \le C e^{-\alpha t}\|z(0) - E\|$ for
all $t \ge 0$. A forward solution is a curve $z$ whose derivative at every time $t \ge 0$,
two-sided, is the right-hand side at $z(t)$; the norm is the maximum norm on $(S, x)$; nothing is
claimed about whether forward solutions exist.

Source: [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the chemostat model with
flocculation* (§4.1, Proposition 4.2, p. 8, and §4.2, Proposition 4.5(1),
p. 10)][fekihsalem2011flocculation] (not read; unverified), which states there, under H0–H4, the
existence, the uniqueness and the local asymptotic stability; the stable-node type and the local
exponential stability are derived here. -/
theorem existsUnique_isPositiveEquilibrium (h : Hypotheses μ d D D₀ D₁) {g : ℝ → ℝ}
    (hg : ∀ S, 0 ≤ S → Tendsto (μ S) atTop (𝓝 (g S))) {ℓ₀ ℓ₁ : EReal}
    (hℓ₀ : IsBreakEven (fun S ↦ μ S 0) D₀ ℓ₀) (hℓ₁ : IsBreakEven g D₁ ℓ₁)
    (hH3 : ∀ S : ℝ, ℓ₀ ≤ S → (S : EReal) < ℓ₁ → ∀ x, 0 ≤ x → deriv (μ S) x < deriv d x)
    (hℓ : ℓ₀ < min ℓ₁ (Sin : EReal)) :
    ∃ y, IsPositiveEquilibrium μ d D Sin y ∧
      (∀ y', IsPositiveEquilibrium μ d D Sin y' → y' = y) ∧
      linearType (reducedJacobian μ d D y).trace (reducedJacobian μ d D y).det = .stableNode ∧
      IsLocallyExponentiallyStable (reducedField μ d D Sin) y := by
  have hℓ01 : ℓ₀ < ℓ₁ := hℓ.trans_le (min_le_left _ _)
  have hℓS : ℓ₀ < Sin := hℓ.trans_le (min_le_right _ _)
  have hD₁ := removalLimit_pos h hg hℓ₀ hℓ₁ hℓ01
  have hSin : 0 < Sin := EReal.coe_pos.1 (lt_of_le_of_lt hℓ₀.nonneg hℓS)
  have hf : D₀ < μ Sin 0 := hℓ₀.gt_of_gt (h.strictMonoOn_left le_rfl) hSin.le hℓS
  have hneg : ∀ x, 0 < x → 0 < substrateOf d D Sin x → excess μ d D Sin x = 0 →
      excessDeriv μ d D Sin x < 0 :=
    fun x hx hγ hk ↦ excessDeriv_neg h hg hℓ₀ hℓ₁ hH3 hℓ01 hx hγ hk
  obtain ⟨n, e, -, hiff, hfacts, hsign, hpar⟩ := positiveEquilibria_enum h hD₁ hSin hf.ne'
    fun x hx hγ hk ↦ (hneg x hx hγ hk).ne
  have heven : ∀ i : Fin n, ¬ Odd (i : ℕ) := by
    intro i hi
    obtain ⟨hx, hγ, hk⟩ := hfacts i
    have := (hsign i).2 hi
    nlinarith [hneg _ hx hγ hk]
  have hn : n = 1 := by
    have hodd : ¬ Even n := fun he ↦ by have := hpar.2 he; linarith
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · rcases Nat.lt_or_ge n 1 with h0 | h1
      · exact absurd (show Even n by rw [show n = 0 by omega]; exact ⟨0, rfl⟩) hodd
      · omega
    · exact absurd (by decide : Odd 1) (heven ⟨1, by omega⟩)
  subst hn
  set y : ℝ × ℝ := (substrateOf d D Sin (e 0), e 0) with hy
  obtain ⟨hx, hγ, hk⟩ := hfacts 0
  have hpos : IsPositiveEquilibrium μ d D Sin y := (hiff y).2 ⟨0, rfl⟩
  obtain ⟨hnode, hdet⟩ := (linearType_of_excessDeriv h hx hγ hk).1 (hneg _ hx hγ hk)
  refine ⟨y, hpos, fun y' hy' ↦ ?_, hnode, ?_⟩
  · obtain ⟨i, rfl⟩ := (hiff y').1 hy'
    rw [Subsingleton.elim i 0]
  · exact isLocallyExponentiallyStable_of (h.differentiableAt_growth _ _ hpos.1 hpos.2.1.le)
      (h.differentiableAt_removal _ hpos.2.1.le) hpos.2.2 (jacobian_facts h hx hγ hk).1 hdet

/-- **No positive equilibrium below the washout threshold.** Let $\mu(S, x)$ be a growth rate and
$d(x)$ a removal rate, for a substrate concentration $S$ and a biomass $x$, let $D$ be a dilution
rate, $S_{in}$ an input substrate concentration and $D_0$, $D_1$ real numbers, and consider the
reduced chemostat $\dot S = D(S_{in} - S) - \mu(S, x)x$, $\dot x = (\mu(S, x) - d(x))x$. Assume the
hypotheses H0–H2: $\mu$, as a function of $(S, x)$, is differentiable at every point with $S \ge 0$
and $x \ge 0$, and $d$ at every $x \ge 0$; $\mu(0, x) = 0$ for $x \ge 0$; $\partial_S\mu(S, x) > 0$
and $\partial_x\mu(S, x) < 0$ for $S > 0$ and $x \ge 0$; $d(0) = D_0 \le D$ and $d(x) \to D_1$ as
$x \to \infty$; and $d'(x) < 0 < d(x) + x\,d'(x)$ for $x \ge 0$. Let $\ell_0$ be the break-even
level of $f(S) = \mu(S, 0)$ at $D_0$, an extended real: the least $s \ge 0$ with $f(s) = D_0$, or
$+\infty$ if there is none. Let $\ell_1$ be an extended real, and assume H3 on $[\ell_0, \ell_1)$:
$d'(x) > \partial_x\mu(S, x)$ for every real $S$ with $\ell_0 \le S < \ell_1$ and every $x \ge 0$.

If $S_{in} < \ell_0 < \ell_1$, there is no positive equilibrium: no equilibrium $(S, x)$ with
$S \ge 0$ and $x > 0$.

Source: [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the chemostat model with
flocculation* (§4.1, Proposition 4.2, p. 8)][fekihsalem2011flocculation] (not read; unverified),
which states it there under H0–H4, with $\lambda_1 = g^{-1}(D_1)$ in place of $\ell_1$, where $g(S)$
is the limit of $\mu(S, x)$ as $x \to \infty$. -/
theorem not_isPositiveEquilibrium (h : Hypotheses μ d D D₀ D₁) {ℓ₀ ℓ₁ : EReal}
    (hℓ₀ : IsBreakEven (fun S ↦ μ S 0) D₀ ℓ₀)
    (hH3 : ∀ S : ℝ, ℓ₀ ≤ S → (S : EReal) < ℓ₁ → ∀ x, 0 ≤ x → deriv (μ S) x < deriv d x)
    (hℓS : (Sin : EReal) < ℓ₀) (hℓ01 : ℓ₀ < ℓ₁) (y : ℝ × ℝ) :
    ¬ IsPositiveEquilibrium μ d D Sin y := by
  intro hy
  obtain ⟨hx, hS, hγ, hk⟩ := (isPositiveEquilibrium_iff_excess h).1 hy
  obtain ⟨s₀, hs₀, hfs₀, rfl⟩ := hℓ₀.exists_eq_of_lt hℓ01
  have hD := h.dilution_pos
  have hγlt : substrateOf d D Sin y.2 < s₀ := by
    have h1 : 0 < y.2 * d y.2 / D := by have := h.removal_pos hx.le; positivity
    have h2 : Sin < s₀ := EReal.coe_lt_coe_iff.1 hℓS
    simp only [substrateOf]
    linarith
  have := growth_lt_removal h hs₀ hfs₀ (hH3 s₀ le_rfl hℓ01) hγ hγlt hx.le
  simp only [excess] at hk
  linarith

/-- **A positive equilibrium above the washout threshold.** Let $\mu(S, x)$ be a growth rate and
$d(x)$ a removal rate, for a substrate concentration $S$ and a biomass $x$, let $D$ be a dilution
rate, $S_{in}$ an input substrate concentration and $D_0$, $D_1$ real numbers, and consider the
reduced chemostat $\dot S = D(S_{in} - S) - \mu(S, x)x$, $\dot x = (\mu(S, x) - d(x))x$. Assume the
hypotheses H0–H2: $\mu$, as a function of $(S, x)$, is differentiable at every point with $S \ge 0$
and $x \ge 0$, and $d$ at every $x \ge 0$; $\mu(0, x) = 0$ for $x \ge 0$; $\partial_S\mu(S, x) > 0$
and $\partial_x\mu(S, x) < 0$ for $S > 0$ and $x \ge 0$; $d(0) = D_0 \le D$ and $d(x) \to D_1$ as
$x \to \infty$; and $d'(x) < 0 < d(x) + x\,d'(x)$ for $x \ge 0$. Assume moreover $D_1 > 0$. Let
$\ell_0$ be the break-even level of $f(S) = \mu(S, 0)$ at $D_0$, an extended real: the least
$s \ge 0$ with $f(s) = D_0$, or $+\infty$ if there is none.

If $\ell_0 < S_{in}$, there is a positive equilibrium: an equilibrium $(S, x)$ with $S \ge 0$ and
$x > 0$.

Source: derived here, for [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the
chemostat model with flocculation* (§4.1, Proposition 4.3,
p. 9)][fekihsalem2011flocculation] (not read; unverified), which states it there for
$\lambda_1 < \lambda_0 < S_{in}$ under H0–H4, with $\lambda_0 = f^{-1}(D_0)$,
$\lambda_1 = g^{-1}(D_1)$ and $g(S)$ the limit of $\mu(S, x)$ as $x \to \infty$; here the hypothesis
$D_1 > 0$ is added, and $\lambda_1 < \lambda_0$, H3 and H4 are not assumed. -/
theorem exists_isPositiveEquilibrium (h : Hypotheses μ d D D₀ D₁) (hD₁ : 0 < D₁) {ℓ₀ : EReal}
    (hℓ₀ : IsBreakEven (fun S ↦ μ S 0) D₀ ℓ₀) (hℓS : ℓ₀ < Sin) :
    ∃ y, IsPositiveEquilibrium μ d D Sin y := by
  have hSin : 0 < Sin := EReal.coe_pos.1 (lt_of_le_of_lt hℓ₀.nonneg hℓS)
  have hf : D₀ < μ Sin 0 := hℓ₀.gt_of_gt (h.strictMonoOn_left le_rfl) hSin.le hℓS
  obtain ⟨xm, hxm, hγxm, hγpos, -⟩ := exists_substrateOf_eq_zero h hD₁ hSin
  have hkxm : excess μ d D Sin xm < 0 := by
    have := h.removal_pos hxm.le
    simp only [excess, hγxm, h.growth_zero xm hxm.le]
    linarith
  have hk0 : 0 < excess μ d D Sin 0 := by rw [excess_zero h]; linarith
  have hγIcc : ∀ x ∈ Icc 0 xm, 0 ≤ substrateOf d D Sin x := fun x hx ↦
    (eq_or_lt_of_le hx.2).elim (fun e ↦ e ▸ hγxm.ge) fun hlt ↦ (hγpos x hx.1 hlt).le
  have hcont : ContinuousOn (fun x ↦ excess μ d D Sin x) (Icc 0 xm) := fun x hx ↦
    (hasDerivAt_excess h hx.1 (hγIcc x hx)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hkz⟩ := intermediate_value_Ioo' hxm.le hcont ⟨hkxm, hk0⟩
  exact ⟨(substrateOf d D Sin z, z), (isPositiveEquilibrium_iff_excess h).2
    ⟨hz.1, rfl, (hγpos z hz.1.le hz.2).le, hkz⟩⟩

/-- Under H0–H2, if the Jacobian matrix at every positive equilibrium has nonzero determinant,
then `k'(x) ≠ 0` at every `x > 0` with `γ(x) > 0` and `k(x) = 0`. -/
private theorem excessDeriv_ne_zero (h : Hypotheses μ d D D₀ D₁)
    (hnd : ∀ y, IsPositiveEquilibrium μ d D Sin y → (reducedJacobian μ d D y).det ≠ 0) {x : ℝ}
    (hx : 0 < x) (hγ : 0 < substrateOf d D Sin x) (hk : excess μ d D Sin x = 0) :
    excessDeriv μ d D Sin x ≠ 0 := by
  have hdet := hnd _
    ((isPositiveEquilibrium_iff_excess h (y := (substrateOf d D Sin x, x))).2 ⟨hx, rfl, hγ.le, hk⟩)
  rw [(jacobian_facts h hx hγ hk).2.1] at hdet
  intro h0
  rw [h0, mul_zero] at hdet
  exact hdet rfl

/-- **Odd count of positive equilibria, alternating stable nodes and saddles.** Let $\mu(S, x)$
be a growth rate and $d(x)$ a removal rate, for a substrate concentration $S$ and a biomass $x$, let
$D$ be a dilution rate, $S_{in}$ an input substrate concentration and $D_0$, $D_1$ real numbers, and
consider the reduced chemostat $\dot S = D(S_{in} - S) - \mu(S, x)x$,
$\dot x = (\mu(S, x) - d(x))x$. Assume the hypotheses H0–H2: $\mu$, as a function of $(S, x)$, is
differentiable at every point with $S \ge 0$ and $x \ge 0$, and $d$ at every $x \ge 0$;
$\mu(0, x) = 0$ for $x \ge 0$; $\partial_S\mu(S, x) > 0$ and $\partial_x\mu(S, x) < 0$ for $S > 0$
and $x \ge 0$; $d(0) = D_0 \le D$ and $d(x) \to D_1$ as $x \to \infty$; and
$d'(x) < 0 < d(x) + x\,d'(x)$ for $x \ge 0$. Assume moreover $D_1 > 0$. Let $\ell_0$ be the
break-even level of $f(S) = \mu(S, 0)$ at $D_0$, an extended real: the least $s \ge 0$ with
$f(s) = D_0$, or $+\infty$ if there is none. Assume $\ell_0 < S_{in}$, and that every positive
equilibrium $E$, an equilibrium $(S, x)$ with $S \ge 0$ and $x > 0$, is nondegenerate: the Jacobian
matrix $J$ of the right-hand side at $E$ has $\det J \ne 0$.

Then the positive equilibria are exactly $e_0, \dots, e_{n-1}$ for some odd $n$, listed by strictly
increasing biomass $x$. With $J$ the Jacobian matrix at $e_i$, $e_i$ is a stable node, $\det J > 0$,
$\operatorname{tr} J < 0$ and $(\operatorname{tr} J)^2 \ge 4 \det J$, for even $i$, and a saddle,
$\det J < 0$, for odd $i$.

Source: derived here, for [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the
chemostat model with flocculation* (§4.1, Proposition 4.3, p. 9, and §4.2, Proposition 4.5(2),
p. 10)][fekihsalem2011flocculation] (not read; unverified), which states it there, in the generic
case, for $\lambda_1 < \lambda_0 < S_{in}$ under H0–H4, with $\lambda_0 = f^{-1}(D_0)$,
$\lambda_1 = g^{-1}(D_1)$ and $g(S)$ the limit of $\mu(S, x)$ as $x \to \infty$; here the hypothesis
$D_1 > 0$ is added, the generic case is read as the nondegeneracy of every positive equilibrium, and
$\lambda_1 < \lambda_0$, H3 and H4 are not assumed. -/
theorem positiveEquilibria_odd (h : Hypotheses μ d D D₀ D₁) (hD₁ : 0 < D₁) {ℓ₀ : EReal}
    (hℓ₀ : IsBreakEven (fun S ↦ μ S 0) D₀ ℓ₀) (hℓS : ℓ₀ < Sin)
    (hnd : ∀ y, IsPositiveEquilibrium μ d D Sin y → (reducedJacobian μ d D y).det ≠ 0) :
    ∃ n, Odd n ∧ ∃ e : Fin n → ℝ × ℝ, StrictMono (fun i ↦ (e i).2) ∧
      (∀ y, IsPositiveEquilibrium μ d D Sin y ↔ y ∈ range e) ∧
      ∀ i, linearType (reducedJacobian μ d D (e i)).trace (reducedJacobian μ d D (e i)).det =
        if Even (i : ℕ) then .stableNode else .saddle := by
  have hSin : 0 < Sin := EReal.coe_pos.1 (lt_of_le_of_lt hℓ₀.nonneg hℓS)
  have hf : D₀ < μ Sin 0 := hℓ₀.gt_of_gt (h.strictMonoOn_left le_rfl) hSin.le hℓS
  obtain ⟨n, e, hmono, hiff, hfacts, hsign, hpar⟩ := positiveEquilibria_enum h hD₁ hSin hf.ne'
    fun x hx hγ hk ↦ excessDeriv_ne_zero h hnd hx hγ hk
  refine ⟨n, ?_, fun i ↦ (substrateOf d D Sin (e i), e i), hmono, fun y ↦ ?_, fun i ↦ ?_⟩
  · rcases Nat.even_or_odd n with he | ho
    · have := hpar.2 he; linarith
    · exact ho
  · rw [hiff y]
    simp only [mem_range, eq_comm]
  · obtain ⟨hx, hγ, hk⟩ := hfacts i
    have hne := excessDeriv_ne_zero h hnd hx hγ hk
    have hlt := linearType_of_excessDeriv h hx hγ hk
    have hs := hsign i
    split_ifs with hi
    · have : excessDeriv μ d D Sin (e i) < 0 := by
        by_contra hc
        push Not at hc
        have hpos : 0 < excessDeriv μ d D Sin (e i) := lt_of_le_of_ne hc (Ne.symm hne)
        exact (Nat.not_odd_iff_even.2 hi) (hs.1 (mul_pos hpos (sub_pos.2 hf)))
      exact (hlt.1 this).1
    · have hodd : Odd (i : ℕ) := Nat.not_even_iff_odd.1 hi
      have hpos := hs.2 hodd
      exact hlt.2 (pos_of_mul_pos_left hpos (sub_pos.2 hf).le)

/-- **Even count of positive equilibria, alternating saddles and stable nodes.** Let $\mu(S, x)$
be a growth rate and $d(x)$ a removal rate, for a substrate concentration $S$ and a biomass $x$, let
$D$ be a dilution rate, $S_{in}$ an input substrate concentration and $D_0$, $D_1$ real numbers, and
consider the reduced chemostat $\dot S = D(S_{in} - S) - \mu(S, x)x$,
$\dot x = (\mu(S, x) - d(x))x$. Assume the hypotheses H0–H2: $\mu$, as a function of $(S, x)$, is
differentiable at every point with $S \ge 0$ and $x \ge 0$, and $d$ at every $x \ge 0$;
$\mu(0, x) = 0$ for $x \ge 0$; $\partial_S\mu(S, x) > 0$ and $\partial_x\mu(S, x) < 0$ for $S > 0$
and $x \ge 0$; $d(0) = D_0 \le D$ and $d(x) \to D_1$ as $x \to \infty$; and
$d'(x) < 0 < d(x) + x\,d'(x)$ for $x \ge 0$. Assume moreover $D_1 > 0$. Let $\ell_0$ be the
break-even level of $f(S) = \mu(S, 0)$ at $D_0$, an extended real: the least $s \ge 0$ with
$f(s) = D_0$, or $+\infty$ if there is none. Assume $S_{in} < \ell_0$, and that every positive
equilibrium $E$, an equilibrium $(S, x)$ with $S \ge 0$ and $x > 0$, is nondegenerate: the Jacobian
matrix $J$ of the right-hand side at $E$ has $\det J \ne 0$.

Then the positive equilibria are exactly $e_0, \dots, e_{n-1}$ for some even $n$, possibly $n = 0$,
listed by strictly increasing biomass $x$. With $J$ the Jacobian matrix at $e_i$, $e_i$ is a saddle,
$\det J < 0$, for even $i$, and a stable node, $\det J > 0$, $\operatorname{tr} J < 0$ and
$(\operatorname{tr} J)^2 \ge 4 \det J$, for odd $i$.

Source: derived here, for [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the
chemostat model with flocculation* (§4.1, Proposition 4.3, p. 9, and §4.2, Proposition 4.5(2),
p. 10)][fekihsalem2011flocculation] (not read; unverified), which states it there, in the generic
case, for $\lambda_1 < S_{in} < \lambda_0$ under H0–H4, with $\lambda_0 = f^{-1}(D_0)$,
$\lambda_1 = g^{-1}(D_1)$ and $g(S)$ the limit of $\mu(S, x)$ as $x \to \infty$; here the hypothesis
$D_1 > 0$ is added, the generic case is read as the nondegeneracy of every positive equilibrium, and
$\lambda_1 < S_{in}$, H3 and H4 are not assumed. -/
theorem positiveEquilibria_even (h : Hypotheses μ d D D₀ D₁) (hD₁ : 0 < D₁) {ℓ₀ : EReal}
    (hℓ₀ : IsBreakEven (fun S ↦ μ S 0) D₀ ℓ₀) (hℓS : (Sin : EReal) < ℓ₀)
    (hnd : ∀ y, IsPositiveEquilibrium μ d D Sin y → (reducedJacobian μ d D y).det ≠ 0) :
    ∃ n, Even n ∧ ∃ e : Fin n → ℝ × ℝ, StrictMono (fun i ↦ (e i).2) ∧
      (∀ y, IsPositiveEquilibrium μ d D Sin y ↔ y ∈ range e) ∧
      ∀ i, linearType (reducedJacobian μ d D (e i)).trace (reducedJacobian μ d D (e i)).det =
        if Even (i : ℕ) then .saddle else .stableNode := by
  rcases le_or_gt Sin 0 with hSin | hSin
  · -- No positive equilibrium: its substrate level would be below `Sin ≤ 0`.
    refine ⟨0, ⟨0, rfl⟩, Fin.elim0, fun i ↦ Fin.elim0 i, fun y ↦ ?_, fun i ↦ Fin.elim0 i⟩
    simp only [range_eq_empty, mem_empty_iff_false, iff_false]
    intro hy
    obtain ⟨hx, -, hγ, -⟩ := (isPositiveEquilibrium_iff_excess h).1 hy
    have hD := h.dilution_pos
    have : 0 < y.2 * d y.2 / D := by have := h.removal_pos hx.le; positivity
    simp only [substrateOf] at hγ
    linarith
  have hf : μ Sin 0 < D₀ := hℓ₀.lt_of_lt (h.strictMonoOn_left le_rfl) (h.continuousOn_left le_rfl)
    (by rw [h.growth_zero 0 le_rfl]; exact h.removal_zero_pos) hSin.le hℓS
  obtain ⟨n, e, hmono, hiff, hfacts, hsign, hpar⟩ := positiveEquilibria_enum h hD₁ hSin hf.ne
    fun x hx hγ hk ↦ excessDeriv_ne_zero h hnd hx hγ hk
  refine ⟨n, hpar.1 (by linarith), fun i ↦ (substrateOf d D Sin (e i), e i), hmono,
    fun y ↦ ?_, fun i ↦ ?_⟩
  · rw [hiff y]
    simp only [mem_range, eq_comm]
  · obtain ⟨hx, hγ, hk⟩ := hfacts i
    have hne := excessDeriv_ne_zero h hnd hx hγ hk
    have hlt := linearType_of_excessDeriv h hx hγ hk
    have hs := hsign i
    split_ifs with hi
    · have : 0 < excessDeriv μ d D Sin (e i) := by
        by_contra hc
        push Not at hc
        have hneg : excessDeriv μ d D Sin (e i) < 0 := lt_of_le_of_ne hc hne
        exact (Nat.not_odd_iff_even.2 hi) (hs.1 (mul_pos_of_neg_of_neg hneg (sub_neg.2 hf)))
      exact hlt.2 this
    · have hodd : Odd (i : ℕ) := Nat.not_even_iff_odd.1 hi
      have hpos := hs.2 hodd
      have : excessDeriv μ d D Sin (e i) < 0 := by
        by_contra hc
        push Not at hc
        nlinarith [sub_neg.2 hf]
      exact (hlt.1 this).1

/-- **Bistability with monotone growth.** Let $\mu(S, x)$ be a growth rate and $d(x)$ a removal
rate, for a substrate concentration $S$ and a biomass $x$, let $D$ be a dilution rate, $S_{in}$ an
input substrate concentration and $D_0$, $D_1$ real numbers, and consider the reduced chemostat
$\dot S = D(S_{in} - S) - \mu(S, x)x$, $\dot x = (\mu(S, x) - d(x))x$. Assume the hypotheses H0–H2:
$\mu$, as a function of $(S, x)$, is differentiable at every point with $S \ge 0$ and $x \ge 0$, and
$d$ at every $x \ge 0$; $\mu(0, x) = 0$ for $x \ge 0$; $\partial_S\mu(S, x) > 0$ and
$\partial_x\mu(S, x) < 0$ for $S > 0$ and $x \ge 0$; $d(0) = D_0 \le D$ and $d(x) \to D_1$ as
$x \to \infty$; and $d'(x) < 0 < d(x) + x\,d'(x)$ for $x \ge 0$. Assume moreover $D_1 > 0$. Let
$\ell_0$ be the break-even level of $f(S) = \mu(S, 0)$ at $D_0$, an extended real: the least
$s \ge 0$ with $f(s) = D_0$, or $+\infty$ if there is none. Assume $S_{in} < \ell_0$, that there is
a positive equilibrium, an equilibrium $(S, x)$ with $S \ge 0$ and $x > 0$, and that the Jacobian
matrix of the right-hand side at every positive equilibrium has nonzero determinant.

Then the washout $(S_{in}, 0)$ and some positive equilibrium are both locally exponentially stable,
and that positive equilibrium is a stable node: its Jacobian matrix $J$ has $\det J > 0$,
$\operatorname{tr} J < 0$ and $(\operatorname{tr} J)^2 \ge 4 \det J$. Here an equilibrium $E$ is
locally exponentially stable when there are $r, C, \alpha > 0$ such that every forward solution $z$
with $\|z(0) - E\| < r$ satisfies $\|z(t) - E\| \le C e^{-\alpha t}\|z(0) - E\|$ for all $t \ge 0$.
A forward solution is a curve $z$ whose derivative at every time $t \ge 0$, two-sided, is the
right-hand side at $z(t)$; the norm is the maximum norm on $(S, x)$; nothing is claimed about
whether forward solutions exist.

Source: derived here, for [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the
chemostat model with flocculation* (§4.2,
p. 11)][fekihsalem2011flocculation] (not read; unverified), which discusses it there for
$\lambda_1 < \lambda_0$, with the numerical example (15)–(16), where $\lambda_0 = f^{-1}(D_0)$,
$\lambda_1 = g^{-1}(D_1)$ and $g(S)$ the limit of $\mu(S, x)$ as $x \to \infty$; here the hypothesis
$D_1 > 0$ and the nondegeneracy of every positive equilibrium are added, and
$\lambda_1 < \lambda_0$, H3 and H4 are not assumed. -/
theorem bistable (h : Hypotheses μ d D D₀ D₁) (hD₁ : 0 < D₁) {ℓ₀ : EReal}
    (hℓ₀ : IsBreakEven (fun S ↦ μ S 0) D₀ ℓ₀) (hℓS : (Sin : EReal) < ℓ₀)
    (hnd : ∀ y, IsPositiveEquilibrium μ d D Sin y → (reducedJacobian μ d D y).det ≠ 0)
    (hex : ∃ y, IsPositiveEquilibrium μ d D Sin y) :
    IsLocallyExponentiallyStable (reducedField μ d D Sin) (Sin, 0) ∧
      ∃ y, IsPositiveEquilibrium μ d D Sin y ∧
        linearType (reducedJacobian μ d D y).trace (reducedJacobian μ d D y).det = .stableNode ∧
        IsLocallyExponentiallyStable (reducedField μ d D Sin) y := by
  obtain ⟨y₀, hy₀⟩ := hex
  have hSin : 0 ≤ Sin := by
    obtain ⟨hx, -, hγ, -⟩ := (isPositiveEquilibrium_iff_excess h).1 hy₀
    have hD := h.dilution_pos
    have : 0 < y₀.2 * d y₀.2 / D := by have := h.removal_pos hx.le; positivity
    simp only [substrateOf] at hγ
    linarith
  refine ⟨((washout_linearType h hℓ₀).2.2 hSin hℓS).2, ?_⟩
  obtain ⟨n, hn, e, -, hiff, htype⟩ := positiveEquilibria_even h hD₁ hℓ₀ hℓS hnd
  obtain ⟨j, -⟩ := (hiff y₀).1 hy₀
  have hn2 : 2 ≤ n := by
    have := j.2
    obtain ⟨m, hm⟩ := hn
    omega
  set i : Fin n := ⟨n - 1, by omega⟩
  have hi : ¬ Even (i : ℕ) := by
    obtain ⟨m, hm⟩ := hn
    simp only [i]
    rw [Nat.not_even_iff_odd]
    exact ⟨m - 1, by omega⟩
  have hnode : linearType (reducedJacobian μ d D (e i)).trace
      (reducedJacobian μ d D (e i)).det = .stableNode := by
    simpa [hi] using htype i
  have hpos : IsPositiveEquilibrium μ d D Sin (e i) := (hiff _).2 ⟨i, rfl⟩
  obtain ⟨hdet, htr, -⟩ :=
    MathlibExt.Biology.Dynamics.PlanarStability.linearType_eq_stableNode_iff.1 hnode
  exact ⟨e i, hpos, hnode, isLocallyExponentiallyStable_of
    (h.differentiableAt_growth _ _ hpos.1 hpos.2.1.le) (h.differentiableAt_removal _ hpos.2.1.le)
    hpos.2.2 htr hdet⟩

end OneSpecies

/-! ### The slow-fast reduction -/

section Reduction

variable {f g : ℝ → ℝ} {D Sin D₀ D₁ a b : ℝ}

/-- `q(x) = b x / (b + a x) = p(x) x`, the isolated biomass on the slow manifold. -/
private noncomputable def qss (a b x : ℝ) : ℝ := b * x / (b + a * x)

private theorem qss_eq (a b x : ℝ) : qss a b x = isolatedFraction a b x * x := by
  simp only [qss, isolatedFraction]
  ring

private theorem hasDerivAt_qss {x : ℝ} (hx : b + a * x ≠ 0) :
    HasDerivAt (fun y ↦ qss a b y) (b ^ 2 / (b + a * x) ^ 2) x := by
  have h1 : HasDerivAt (fun x ↦ b * x) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  have h2 : HasDerivAt (fun x ↦ b + a * x) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).const_add b
  have h3 := h1.fun_div h2 hx
  have e : (b * (b + a * x) - b * x * a) / (b + a * x) ^ 2 = b ^ 2 / (b + a * x) ^ 2 := by ring
  rw [e] at h3
  simpa only [qss] using h3

/-- For `b > 0`, `|q(x) - q(y)| ≤ 4 |x - y|` whenever `b + a x ≥ b / 2` and `b + a y ≥ b / 2`.
-/
private theorem abs_qss_sub_le (hb : 0 < b) {x y : ℝ} (hx : b / 2 ≤ b + a * x)
    (hy : b / 2 ≤ b + a * y) : |qss a b x - qss a b y| ≤ 4 * |x - y| := by
  have hx0 : 0 < b + a * x := by linarith
  have hy0 : 0 < b + a * y := by linarith
  have hx1 : b + a * x ≠ 0 := hx0.ne'
  have hy1 : b + a * y ≠ 0 := hy0.ne'
  have e : qss a b x - qss a b y = b ^ 2 * (x - y) / ((b + a * x) * (b + a * y)) := by
    simp only [qss]
    rw [div_sub_div _ _ hx1 hy1]
    congr 1
    ring
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos hx0 hy0), abs_of_pos (by positivity : 0 < b ^ 2)]
  rw [div_le_iff₀ (mul_pos hx0 hy0)]
  have : b ^ 2 ≤ 4 * ((b + a * x) * (b + a * y)) := by nlinarith
  nlinarith [abs_nonneg (x - y)]

private theorem abs_qss_le (hb : 0 < b) {x : ℝ} (hx : b / 2 ≤ b + a * x) :
    |qss a b x| ≤ 2 * |x| := by
  have := abs_qss_sub_le (a := a) hb hx (y := 0) (by simp; linarith)
  simp only [qss, mul_zero, add_zero, zero_div, sub_zero] at this
  simp only [qss]
  have hx0 : 0 < b + a * x := by linarith
  rw [abs_div, abs_mul, abs_of_pos hb, abs_of_pos hx0, div_le_iff₀ hx0]
  nlinarith [abs_nonneg x]

/-- The fast terms cancel in `(u + v)'`. -/
private theorem field_add (ε : ℝ) (z : ℝ × ℝ × ℝ) :
    (field f g D Sin D₀ D₁ a b ε z).2.1 + (field f g D Sin D₀ D₁ a b ε z).2.2 =
      (f z.1 - D₀) * z.2.1 + (g z.1 - D₁) * z.2.2 := by
  simp only [field]
  ring

/-- For `b + a (u + v) ≠ 0`, the field has `u' = (f(S) - D₀) u - ((a x + b) / ε) (u - q(x))`
with `x = u + v`. -/
private theorem field_isolated (ε : ℝ) (z : ℝ × ℝ × ℝ) (hx : b + a * (z.2.1 + z.2.2) ≠ 0) :
    (field f g D Sin D₀ D₁ a b ε z).2.1 =
      (f z.1 - D₀) * z.2.1 - (a * (z.2.1 + z.2.2) + b) / ε * (z.2.1 - qss a b (z.2.1 + z.2.2)) := by
  simp only [field, qss]
  field_simp
  ring

/-- For `b + a (u + v) ≠ 0`, the slow components `(S', u' + v')` of the full field are the
reduced field at `(S, u + v)` plus terms proportional to `w = u - q(u + v)`. -/
private theorem field_slow (ε : ℝ) (z : ℝ × ℝ × ℝ) (hx : b + a * (z.2.1 + z.2.2) ≠ 0) :
    ((field f g D Sin D₀ D₁ a b ε z).1,
        (field f g D Sin D₀ D₁ a b ε z).2.1 + (field f g D Sin D₀ D₁ a b ε z).2.2) -
      reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin (z.1, z.2.1 + z.2.2) =
      (-(f z.1 - g z.1) * (z.2.1 - qss a b (z.2.1 + z.2.2)),
        (f z.1 - g z.1 - D₀ + D₁) * (z.2.1 - qss a b (z.2.1 + z.2.2))) := by
  rw [field_add]
  simp only [field, reducedField, reducedGrowth, reducedRemoval, qss, Prod.mk_sub_mk]
  ext <;> simp only <;> field_simp <;> ring

/-- **Comparison for a strongly damped scalar equation.** If `w` is continuous on `[0, τ]`
with right derivative `-r(t) w(t) + F(t)` at every `t ∈ [0, τ)`, where `r ≥ κ > 0` and
`|F| ≤ C` with `C ≥ 0`, then `|w(t)| ≤ |w(0)| e^{-κ t} + C / κ` on `[0, τ]`. -/
private theorem abs_le_of_hasDerivWithinAt {w r F : ℝ → ℝ} {τ κ C : ℝ} (hκ : 0 < κ)
    (hC : 0 ≤ C) (hw : ContinuousOn w (Icc 0 τ))
    (hw' : ∀ t ∈ Ico 0 τ, HasDerivWithinAt w (-(r t) * w t + F t) (Ici t) t)
    (hr : ∀ t ∈ Ico 0 τ, κ ≤ r t) (hF : ∀ t ∈ Ico 0 τ, |F t| ≤ C) :
    ∀ t ∈ Icc 0 τ, |w t| ≤ |w 0| * Real.exp (-(κ * t)) + C / κ := by
  intro t ht
  have key : ∀ δ > 0, |w t| ≤ |w 0| * Real.exp (-(κ * t)) + C / κ + δ := by
    intro δ hδ
    set B : ℝ → ℝ := fun t ↦ |w 0| * Real.exp (-(κ * t)) + C / κ + δ with hB
    have hBd : ∀ t, HasDerivAt B (-(κ * (|w 0| * Real.exp (-(κ * t))))) t := by
      intro t
      have := ((((hasDerivAt_id' t).const_mul κ).fun_neg.exp).const_mul |w 0|).add_const (C / κ)
        |>.add_const δ
      convert this using 1
      ring
    have hBpos : ∀ t, C / κ + δ ≤ B t := fun t ↦ by
      have := Real.exp_pos (-(κ * t))
      have : 0 ≤ |w 0| * Real.exp (-(κ * t)) := by positivity
      simp only [hB]
      linarith
    have hC' : 0 ≤ C / κ := div_nonneg hC hκ.le
    have h1 : ∀ t ∈ Icc 0 τ, w t ≤ B t := by
      refine image_le_of_deriv_right_lt_deriv_boundary hw hw' ?_ hBd fun s hs hws ↦ ?_
      · simp only [hB, mul_zero, neg_zero, Real.exp_zero, mul_one]
        linarith [le_abs_self (w 0)]
      · have hpos : 0 < w s := by linarith [hBpos s]
        have h1 : -(r s) * w s ≤ -κ * w s := by nlinarith [hr s hs]
        have h2 : F s ≤ C := (le_abs_self _).trans (hF s hs)
        have h3 : κ * B s = κ * (|w 0| * Real.exp (-(κ * s))) + C + κ * δ := by
          simp only [hB]; field_simp
        nlinarith
    have h2 : ∀ t ∈ Icc 0 τ, (-w) t ≤ B t := by
      refine image_le_of_deriv_right_lt_deriv_boundary hw.neg (fun s hs ↦ (hw' s hs).neg) ?_ hBd
        fun s hs hws ↦ ?_
      · simp only [Pi.neg_apply, hB, mul_zero, neg_zero, Real.exp_zero, mul_one]
        linarith [neg_abs_le (w 0)]
      · rw [Pi.neg_apply] at hws
        have hneg : w s < 0 := by linarith [hBpos s]
        have h1 : r s * w s ≤ κ * w s := by nlinarith [hr s hs]
        have h2 : -F s ≤ C := (neg_le_abs _).trans (hF s hs)
        have h3 : κ * B s = κ * (|w 0| * Real.exp (-(κ * s))) + C + κ * δ := by
          simp only [hB]; field_simp
        nlinarith
    have h2t := h2 t ht
    rw [Pi.neg_apply] at h2t
    exact abs_le.2 ⟨by linarith, h1 t ht⟩
  exact le_of_forall_pos_le_add key

private theorem hasDerivWithinAt_fst' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E × F} {γ' : E × F} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ γ' s t) : HasDerivWithinAt (fun t ↦ (γ t).1) γ'.1 s t := by
  have := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t h
  exact this

private theorem hasDerivWithinAt_snd' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E × F} {γ' : E × F} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ γ' s t) : HasDerivWithinAt (fun t ↦ (γ t).2) γ'.2 s t := by
  have := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t h
  exact this

/-- A bound on the net per-capita growth `μ - d` of the reduced model. -/
private theorem abs_reducedGrowth_sub_le (hb : 0 < b) {S x Mf A : ℝ} (hfS : |f S| ≤ Mf)
    (hgS : |g S| ≤ Mf) (hx : b / 2 ≤ b + a * x) (hax : |a * x| ≤ A) :
    |reducedGrowth f g a b S x - reducedRemoval a b D₀ D₁ x| ≤
      2 * (b * (Mf + |D₀|) + A * (Mf + |D₁|)) / b := by
  have hx0 : 0 < b + a * x := by linarith
  have e : reducedGrowth f g a b S x - reducedRemoval a b D₀ D₁ x =
      (b * (f S - D₀) + a * x * (g S - D₁)) / (b + a * x) := by
    simp only [reducedGrowth, reducedRemoval]
    rw [div_sub_div_same]
    ring_nf
  rw [e, abs_div, abs_of_pos hx0, div_le_div_iff₀ hx0 hb]
  have h1 : |b * (f S - D₀) + a * x * (g S - D₁)| ≤ b * (Mf + |D₀|) + A * (Mf + |D₁|) := by
    calc |b * (f S - D₀) + a * x * (g S - D₁)|
        ≤ |b * (f S - D₀)| + |a * x * (g S - D₁)| := abs_add_le _ _
      _ = b * |f S - D₀| + |a * x| * |g S - D₁| := by rw [abs_mul, abs_mul, abs_of_pos hb]
      _ ≤ b * (Mf + |D₀|) + A * (Mf + |D₁|) := by
          have h2 : |f S - D₀| ≤ Mf + |D₀| := (abs_sub _ _).trans (by linarith)
          have h3 : |g S - D₁| ≤ Mf + |D₁| := (abs_sub _ _).trans (by linarith)
          have h4 : 0 ≤ A := (abs_nonneg _).trans hax
          gcongr
  have hpos : 0 ≤ b * (Mf + |D₀|) + A * (Mf + |D₁|) := (abs_nonneg _).trans h1
  nlinarith

/-- For continuous `f` and `g` and `a, b > 0`, a solution of the reduced model with
flocculation on `[0, T]` with `x(0) ≥ 0` has `x(t) ≥ 0` on `[0, T]`. -/
private theorem reduced_snd_nonneg (hf : Continuous f) (hg : Continuous g) (ha : 0 < a)
    (hb : 0 < b) {T : ℝ} {Y : ℝ → ℝ × ℝ}
    (hY : IsIntegralCurveOn Y
      (fun _ ↦ reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin) (Icc 0 T))
    (hY0 : 0 ≤ (Y 0).2) : ∀ t ∈ Icc 0 T, 0 ≤ (Y t).2 := by
  rcases lt_or_ge T 0 with hT | hT
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  have hYc := hY.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hYc
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    (s := Icc (-M) M)
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    (s := Icc (-M) M)
  set Mf := max Cf Cg
  have hS : ∀ t ∈ Icc 0 T, (Y t).1 ∈ Icc (-M) M := fun t ht ↦
    abs_le.1 ((norm_fst_le (Y t)).trans (hM t ht))
  have hx2 : ContinuousOn (fun t ↦ (Y t).2) (Icc 0 T) := continuous_snd.comp_continuousOn hYc
  set K := 2 * (b * (Mf + |D₀|) + b / 2 * (Mf + |D₁|)) / b
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t ↦ (Y t).2)
      ((reducedGrowth f g a b (Y t).1 (Y t).2 - reducedRemoval a b D₀ D₁ (Y t).2) * (Y t).2)
      (Ici t) t := fun t ht ↦
    (hasDerivWithinAt_snd' (hY t (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  refine fun t ht ↦ (IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (s := {t | 0 ≤ (Y t).2}) ?_ hY0 ?_) ht
  · rw [inter_comm]
    exact hx2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  intro t ht hsub
  have hcont := hx2 t (Ico_subset_Icc_self ht)
  have h00 : 0 ≤ (Y t).2 := hsub ⟨ht.1, le_rfl⟩
  rcases eq_or_lt_of_le h00 with h0 | hpos
  · -- `x(t) = 0`: near `t` the equation is linear with a bounded coefficient, so `x = 0`.
    have hev : ∀ᶠ t' in 𝓝[≥] t, t' ∈ Icc 0 T ∧ |(Y t').2| < b / (2 * a) := by
      have h1 : ∀ᶠ t' in 𝓝[Icc 0 T] t, |(Y t').2| < b / (2 * a) := by
        have : Tendsto (fun t' ↦ |(Y t').2|) (𝓝[Icc 0 T] t) (𝓝 0) := by
          have := hcont.abs.tendsto; rwa [← h0, abs_zero] at this
        exact this.eventually (gt_mem_nhds (by positivity))
      have hmem : Icc 0 T ∈ 𝓝[≥] t := Icc_mem_nhdsGE_of_mem ht
      exact (Filter.eventually_mem_set.2 hmem).and (h1.filter_mono (nhdsWithin_le_of_mem hmem))
    obtain ⟨u, hu, hsub'⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    set δ := (u - t) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith [mem_Ioi.1 hu]
    have hI : ∀ t' ∈ Icc t (t + δ), t' ∈ Icc 0 T ∧ |(Y t').2| < b / (2 * a) := fun t' ht' ↦
      hsub' ⟨ht'.1, by simp only [δ] at ht'; linarith [ht'.2, mem_Ioi.1 hu]⟩
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
      (hx2.mono fun t' ht' ↦ (hI t' ht').1)
      (fun t' ht' ↦ hd t' ⟨(hI t' (Ico_subset_Icc_self ht')).1.1,
        lt_of_lt_of_le ht'.2 (hI (t + δ) ⟨by linarith, le_rfl⟩).1.2⟩) h0.symm
      (fun t' ht' ↦ by
        obtain ⟨hmem, hsmall⟩ := hI t' (Ico_subset_Icc_self ht')
        have hax : |a * (Y t').2| ≤ b / 2 := by
          rw [abs_mul, abs_of_pos ha]
          have : a * |(Y t').2| < a * (b / (2 * a)) := mul_lt_mul_of_pos_left hsmall ha
          have e : a * (b / (2 * a)) = b / 2 := by field_simp
          linarith
        have hxlow : b / 2 ≤ b + a * (Y t').2 := by
          have := neg_abs_le (a * (Y t').2); linarith
        have hbound := abs_reducedGrowth_sub_le (D₀ := D₀) (D₁ := D₁) hb
          ((hCf _ (hS t' hmem)).trans (le_max_left _ _)) ((hCg _ (hS t' hmem)).trans
            (le_max_right _ _)) hxlow hax
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _))
    filter_upwards [Ioo_mem_nhdsGT (by linarith : t < t + δ)] with t' ht'
    exact (hzero t' ⟨ht'.1.le, ht'.2.le⟩).symm.le
  · -- `x(t) > 0`: by continuity.
    have hmem : Icc 0 T ∈ 𝓝[≥] t := Icc_mem_nhdsGE_of_mem ht
    have h1 : ∀ᶠ t' in 𝓝[Icc 0 T] t, 0 < (Y t').2 := hcont.eventually (lt_mem_nhds hpos)
    have h2 : ∀ᶠ t' in 𝓝[≥] t, 0 < (Y t').2 := h1.filter_mono (nhdsWithin_le_of_mem hmem)
    filter_upwards [h2.filter_mono (nhdsWithin_mono t Ioi_subset_Ici_self)] with t' ht'
    exact ht'.le

/-- `gronwallBound δ K η x ≤ (δ + η / K) e^{K T}` for `δ, η ≥ 0`, `K > 0` and `0 ≤ x ≤ T`. -/
private theorem gronwallBound_le {δ K η x T : ℝ} (hδ : 0 ≤ δ) (hK : 0 < K) (hη : 0 ≤ η)
    (hx : 0 ≤ x) (hxT : x ≤ T) : gronwallBound δ K η x ≤ (δ + η / K) * Real.exp (K * T) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have h1 : Real.exp (K * x) ≤ Real.exp (K * T) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : 0 ≤ η / K := div_nonneg hη hK.le
  have h3 : 1 ≤ Real.exp (K * x) := Real.one_le_exp (by positivity)
  nlinarith

/-- For `b > 0`, the error function of the reduction tends to `0` as `ε → 0⁺`. -/
private theorem tendsto_errorBound {A B C P L' T b : ℝ} (hb : 0 < b) :
    Tendsto (fun ε ↦ (A * √ε + B * (C * Real.exp (-(b / (2 * ε) * √ε)) + 2 * ε * P / b) / L') *
      Real.exp (L' * T) + 2 * ε * P / b) (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun ε : ℝ ↦ √ε) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.sqrt_zero] at this
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsqpos : Tendsto (fun ε : ℝ ↦ √ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hsq, eventually_nhdsWithin_of_forall fun ε hε ↦
      Real.sqrt_pos.2 hε⟩
  have harg : Tendsto (fun ε ↦ b / (2 * ε) * √ε) (𝓝[>] 0) atTop := by
    have h1 := (tendsto_inv_nhdsGT_zero.comp hsqpos).const_mul_atTop (by positivity : 0 < b / 2)
    refine h1.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have hε' : 0 < ε := hε
    obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ ε = r ^ 2 :=
      ⟨√ε, Real.sqrt_pos.2 hε', (Real.sq_sqrt hε'.le).symm⟩
    simp only [Function.comp, Real.sqrt_sq hr.le]
    field_simp
  have hexp : Tendsto (fun ε ↦ Real.exp (-(b / (2 * ε) * √ε))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
  have h2 : Tendsto (fun ε : ℝ ↦ 2 * ε * P / b) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hid.const_mul 2).mul_const P).div_const b
  have h3 := ((hexp.const_mul C).add h2).const_mul B |>.div_const L'
  have := (((hsq.const_mul A).add h3).mul_const (Real.exp (L' * T))).add h2
  simpa using this

/-- For `b + a (u + v) ≠ 0` and `|f(S)|, |g(S)| ≤ Mf`, the slow components of the full field
differ from the reduced field by at most `(2 Mf + |D₀| + |D₁|) |u - q(u + v)|` in the
maximum norm. -/
private theorem norm_field_slow_sub_le (ε : ℝ) (z : ℝ × ℝ × ℝ) {Mf : ℝ}
    (hne : b + a * (z.2.1 + z.2.2) ≠ 0) (hfS : |f z.1| ≤ Mf) (hgS : |g z.1| ≤ Mf) :
    ‖((field f g D Sin D₀ D₁ a b ε z).1,
        (field f g D Sin D₀ D₁ a b ε z).2.1 + (field f g D Sin D₀ D₁ a b ε z).2.2) -
      reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin (z.1, z.2.1 + z.2.2)‖ ≤
      (2 * Mf + |D₀| + |D₁|) * |z.2.1 - qss a b (z.2.1 + z.2.2)| := by
  rw [field_slow ε z hne, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |-(f z.1 - g z.1)| ≤ 2 * Mf + |D₀| + |D₁| := by
    rw [abs_neg]
    exact (abs_sub _ _).trans (by linarith [abs_nonneg D₀, abs_nonneg D₁])
  have h2 : |f z.1 - g z.1 - D₀ + D₁| ≤ 2 * Mf + |D₀| + |D₁| := by
    have := abs_add_le (f z.1 - g z.1 - D₀) D₁
    have := abs_sub (f z.1 - g z.1) D₀
    have := abs_sub (f z.1) (g z.1)
    linarith
  exact max_le (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

/-- **The fast estimate.** For `ε, b > 0`, along a solution of the full model on `[0, τ]` that
stays where `b + a x ≥ b / 2` and the stated bounds hold, the deviation `w = u - q(u + v)`
from the slow manifold satisfies `|w(t)| ≤ |w(0)| e^{-b t / (2 ε)} + 2 ε C / b`. -/
private theorem fast_estimate {z : ℝ → ℝ × ℝ × ℝ} {ε τ Mf U V C : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hz : ∀ t ∈ Icc 0 τ, HasDerivWithinAt z (field f g D Sin D₀ D₁ a b ε (z t)) (Icc 0 τ) t)
    (hden : ∀ t ∈ Icc 0 τ, b / 2 ≤ b + a * ((z t).2.1 + (z t).2.2))
    (hfS : ∀ t ∈ Icc 0 τ, |f (z t).1| ≤ Mf) (hgS : ∀ t ∈ Icc 0 τ, |g (z t).1| ≤ Mf)
    (huB : ∀ t ∈ Icc 0 τ, |(z t).2.1| ≤ U) (hvB : ∀ t ∈ Icc 0 τ, |(z t).2.2| ≤ V)
    (hC : (Mf + |D₀|) * U + 4 * ((Mf + |D₀|) * U + (Mf + |D₁|) * V) ≤ C) (hC0 : 0 ≤ C) :
    ∀ t ∈ Icc 0 τ, |(z t).2.1 - qss a b ((z t).2.1 + (z t).2.2)| ≤
      |(z 0).2.1 - qss a b ((z 0).2.1 + (z 0).2.2)| * Real.exp (-(b / (2 * ε) * t)) +
        2 * ε * C / b := by
  set F := field f g D Sin D₀ D₁ a b ε
  have hκ0 : 0 < b / (2 * ε) := by positivity
  have hd2 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun t ↦ (z t).2.1) (F (z t)).2.1 (Icc 0 τ) t :=
    fun t ht ↦ hasDerivWithinAt_fst' (hasDerivWithinAt_snd' (hz t ht))
  have hd3 : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun t ↦ (z t).2.2) (F (z t)).2.2 (Icc 0 τ) t :=
    fun t ht ↦ hasDerivWithinAt_snd' (hasDerivWithinAt_snd' (hz t ht))
  have hdx : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun t ↦ (z t).2.1 + (z t).2.2)
      ((F (z t)).2.1 + (F (z t)).2.2) (Icc 0 τ) t := fun t ht ↦ (hd2 t ht).add (hd3 t ht)
  have hne : ∀ t ∈ Icc 0 τ, b + a * ((z t).2.1 + (z t).2.2) ≠ 0 := fun t ht ↦
    (by linarith [hden t ht] : (0 : ℝ) < b + a * ((z t).2.1 + (z t).2.2)).ne'
  have hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun t ↦ (z t).2.1 - qss a b ((z t).2.1 + (z t).2.2))
      ((F (z t)).2.1 - b ^ 2 / (b + a * ((z t).2.1 + (z t).2.2)) ^ 2 *
        ((F (z t)).2.1 + (F (z t)).2.2)) (Icc 0 τ) t := by
    intro t ht
    have hq := (hasDerivAt_qss (hne t ht)).comp_hasDerivWithinAt t (hdx t ht)
    exact (hd2 t ht).sub hq
  have hxd : ∀ t ∈ Icc 0 τ, |(F (z t)).2.1 + (F (z t)).2.2| ≤
      (Mf + |D₀|) * U + (Mf + |D₁|) * V := by
    intro t ht
    rw [field_add]
    have h1 : |f (z t).1 - D₀| ≤ Mf + |D₀| := (abs_sub _ _).trans (by linarith [hfS t ht])
    have h2 : |g (z t).1 - D₁| ≤ Mf + |D₁| := (abs_sub _ _).trans (by linarith [hgS t ht])
    have hp1 : |f (z t).1 - D₀| * |(z t).2.1| ≤ (Mf + |D₀|) * U :=
      mul_le_mul h1 (huB t ht) (abs_nonneg _) ((abs_nonneg _).trans h1)
    have hp2 : |g (z t).1 - D₁| * |(z t).2.2| ≤ (Mf + |D₁|) * V :=
      mul_le_mul h2 (hvB t ht) (abs_nonneg _) ((abs_nonneg _).trans h2)
    have h3 := abs_add_le ((f (z t).1 - D₀) * (z t).2.1) ((g (z t).1 - D₁) * (z t).2.2)
    rw [abs_mul, abs_mul] at h3
    linarith
  have key := abs_le_of_hasDerivWithinAt
    (w := fun t ↦ (z t).2.1 - qss a b ((z t).2.1 + (z t).2.2))
    (r := fun t ↦ (a * ((z t).2.1 + (z t).2.2) + b) / ε)
    (F := fun t ↦ (f (z t).1 - D₀) * (z t).2.1 -
      b ^ 2 / (b + a * ((z t).2.1 + (z t).2.2)) ^ 2 * ((F (z t)).2.1 + (F (z t)).2.2))
    (τ := τ) hκ0 hC0 (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ by
      have htI : t ∈ Icc 0 τ := Ico_subset_Icc_self ht
      refine ((hd t htI).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)).congr_deriv ?_
      rw [field_isolated ε (z t) (hne t htI)]
      ring)
    (fun t ht ↦ by
      have hd' := hden t (Ico_subset_Icc_self ht)
      change b / (2 * ε) ≤ (a * ((z t).2.1 + (z t).2.2) + b) / ε
      rw [div_le_div_iff₀ (by positivity) hε]
      nlinarith)
    (fun t ht ↦ by
      have htI : t ∈ Icc 0 τ := Ico_subset_Icc_self ht
      have h1 : |f (z t).1 - D₀| ≤ Mf + |D₀| := (abs_sub _ _).trans (by linarith [hfS t htI])
      have hq4 : b ^ 2 / (b + a * ((z t).2.1 + (z t).2.2)) ^ 2 ≤ 4 := by
        have hd' := hden t htI
        have hpos : 0 < (b + a * ((z t).2.1 + (z t).2.2)) ^ 2 := pow_pos (by linarith) 2
        rw [div_le_iff₀ hpos]
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ b / 2) hd' 2
        have e : b ^ 2 = 4 * (b / 2) ^ 2 := by ring
        linarith
      have hq0 : 0 ≤ b ^ 2 / (b + a * ((z t).2.1 + (z t).2.2)) ^ 2 := by positivity
      calc |(f (z t).1 - D₀) * (z t).2.1 -
            b ^ 2 / (b + a * ((z t).2.1 + (z t).2.2)) ^ 2 * ((F (z t)).2.1 + (F (z t)).2.2)|
          ≤ |f (z t).1 - D₀| * |(z t).2.1| +
            b ^ 2 / (b + a * ((z t).2.1 + (z t).2.2)) ^ 2 * |(F (z t)).2.1 + (F (z t)).2.2| := by
            rw [← abs_mul, ← abs_of_nonneg hq0, ← abs_mul, abs_of_nonneg hq0]
            exact abs_sub _ _
        _ ≤ (Mf + |D₀|) * U + 4 * ((Mf + |D₀|) * U + (Mf + |D₁|) * V) := by
            have hp1 : |f (z t).1 - D₀| * |(z t).2.1| ≤ (Mf + |D₀|) * U :=
              mul_le_mul h1 (huB t htI) (abs_nonneg _) ((abs_nonneg _).trans h1)
            have hp2 : b ^ 2 / (b + a * ((z t).2.1 + (z t).2.2)) ^ 2 *
                |(F (z t)).2.1 + (F (z t)).2.2| ≤ 4 * ((Mf + |D₀|) * U + (Mf + |D₁|) * V) :=
              mul_le_mul hq4 (hxd t htI) (abs_nonneg _) (by norm_num)
            linarith
        _ ≤ C := hC)
  intro t ht
  have h := key t ht
  have e : C / (b / (2 * ε)) = 2 * ε * C / b := by
    rw [div_div_eq_mul_div]
    ring
  rw [e] at h
  exact h

/-- **The slow estimate.** Let `0 ≤ τ ≤ T`, `L > 0`, `η ≥ 0` and `MG ≤ MY`. Let `Yε` and `Y`
stay on `[0, τ]` in a set where `G` is `L`-Lipschitz and bounded by `MG`, start at the same
point, with `Y' = G(Y)`, `‖Yε'‖ ≤ MY` and `‖Yε' - G(Yε)‖ ≤ η` from time `√ε` on. Then
`‖Yε - Y‖ ≤ (2 MY √ε + η / L) e^{L T}` on `[0, τ]`. -/
private theorem slow_estimate {Yε Y Yε' : ℝ → ℝ × ℝ} {G : ℝ × ℝ → ℝ × ℝ} {K : Set (ℝ × ℝ)}
    {L : NNReal} {ε τ T MG MY η : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hL : 0 < (L : ℝ)) (hη : 0 ≤ η)
    (hYε : ∀ t ∈ Icc 0 τ, HasDerivWithinAt Yε (Yε' t) (Icc 0 τ) t)
    (hY : ∀ t ∈ Icc 0 τ, HasDerivWithinAt Y (G (Y t)) (Icc 0 τ) t) (h0 : Yε 0 = Y 0)
    (hin : ∀ t ∈ Icc 0 τ, Yε t ∈ K) (hYin : ∀ t ∈ Icc 0 τ, Y t ∈ K)
    (hLip : LipschitzOnWith L G K) (hMG : ∀ y ∈ K, ‖G y‖ ≤ MG) (hMGY : MG ≤ MY)
    (hspeed : ∀ t ∈ Icc 0 τ, ‖Yε' t‖ ≤ MY)
    (hrem : ∀ t ∈ Icc 0 τ, √ε ≤ t → ‖Yε' t - G (Yε t)‖ ≤ η) :
    ∀ t ∈ Icc 0 τ, ‖Yε t - Y t‖ ≤ (2 * MY * √ε + η / L) * Real.exp (L * T) := by
  have hmv : ∀ t ∈ Icc 0 τ, ‖Yε t - Y t‖ ≤ 2 * MY * t := by
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := Yε) (C := MY) hYε
      (fun t ht ↦ hspeed t (Ico_subset_Icc_self ht))
    have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := Y) (C := MG) hY
      (fun t ht ↦ hMG _ (hYin t (Ico_subset_Icc_self ht)))
    intro t ht
    have e : Yε t - Y t = (Yε t - Yε 0) - (Y t - Y 0) := by rw [h0]; abel
    rw [e]
    have h3 := h1 t ht
    have h4 := h2 t ht
    have ht0 : 0 ≤ t := ht.1
    have h5 := mul_le_mul_of_nonneg_right hMGY ht0
    rw [sub_zero] at h3 h4
    calc ‖(Yε t - Yε 0) - (Y t - Y 0)‖ ≤ ‖Yε t - Yε 0‖ + ‖Y t - Y 0‖ := norm_sub_le _ _
      _ ≤ 2 * MY * t := by linarith
  have hMY0 : 0 ≤ MY := (norm_nonneg _).trans (hspeed 0 ⟨le_rfl, hτ⟩)
  have hexp : 1 ≤ Real.exp (L * T) := Real.one_le_exp (mul_nonneg hL.le (hτ.trans hτT))
  intro t ht
  rcases le_or_gt t (√ε) with hts | hts
  · have h1 := hmv t ht
    have h2 : 2 * MY * t ≤ 2 * MY * √ε := mul_le_mul_of_nonneg_left hts (by positivity)
    have h3 : 0 ≤ η / L := div_nonneg hη hL.le
    have h4 : 0 ≤ 2 * MY * √ε := by positivity
    have h5 : 0 ≤ (2 * MY * √ε + η / L) * (Real.exp (L * T) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  have ht1 : √ε ∈ Icc 0 τ := ⟨Real.sqrt_nonneg _, hts.le.trans ht.2⟩
  have hδ₀ : dist (Yε √ε) (Y √ε) ≤ 2 * MY * √ε := by rw [dist_eq_norm]; exact hmv _ ht1
  have hsub : Icc (√ε) τ ⊆ Icc 0 τ := Icc_subset_Icc_left (Real.sqrt_nonneg _)
  have hgr := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ ↦ G) (s := fun _ ↦ K)
    (K := L) (δ := 2 * MY * √ε) (εf := η) (εg := 0) (fun _ _ ↦ hLip)
    (fun t' ht' ↦ (hYε t' (hsub ht')).continuousWithinAt.mono hsub)
    (fun t' ht' ↦ (hYε t' (hsub (Ico_subset_Icc_self ht'))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨(Real.sqrt_nonneg _).trans ht'.1, ht'.2⟩))
    (fun t' ht' ↦ by
      rw [dist_eq_norm]
      exact hrem t' (hsub (Ico_subset_Icc_self ht')) ht'.1)
    (fun t' ht' ↦ hin t' (hsub (Ico_subset_Icc_self ht')))
    (fun t' ht' ↦ (hY t' (hsub ht')).continuousWithinAt.mono hsub)
    (fun t' ht' ↦ (hY t' (hsub (Ico_subset_Icc_self ht'))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨(Real.sqrt_nonneg _).trans ht'.1, ht'.2⟩))
    (fun t' _ ↦ by simp)
    (fun t' ht' ↦ hYin t' (hsub (Ico_subset_Icc_self ht'))) hδ₀ t ⟨hts.le, ht.2⟩
  rw [dist_eq_norm, add_zero] at hgr
  exact hgr.trans (gronwallBound_le (by positivity) hL hη (by linarith)
    (by linarith [ht.2, Real.sqrt_nonneg ε]))

/-- **Bootstrapping the estimates for one `ε`.** For `ε, b > 0` and `T ≥ 0`, a full solution and
a reduced solution on `[0, T]` whose slow variables `(S, u + v)` agree at time `0`, and under the
stated bounds, if the error bound `e` is below the tube radius `r` and `2 ε C / b < 1`, the full
solution stays in the tube of radius `r` around the reduced solution on `[0, T]`, and the fast
and slow estimates hold there. -/
private theorem bootstrap {z : ℝ → ℝ × ℝ × ℝ} {Y : ℝ → ℝ × ℝ} {Kb : Set (ℝ × ℝ)} {L : NNReal}
    {ε T r Mf MG Xb CF Mr MY w₀ e : ℝ} (hε : 0 < ε) (hb : 0 < b) (hT : 0 ≤ T)
    (hzε : IsIntegralCurveOn z (fun _ ↦ field f g D Sin D₀ D₁ a b ε) (Icc 0 T))
    (hY : IsIntegralCurveOn Y
      (fun _ ↦ reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin) (Icc 0 T))
    (hY0eq : ((z 0).1, (z 0).2.1 + (z 0).2.2) = Y 0)
    (hw0eq : (z 0).2.1 - qss a b ((z 0).2.1 + (z 0).2.2) = w₀)
    (htube : ∀ t ∈ Icc 0 T, ∀ y : ℝ × ℝ, ‖y - Y t‖ ≤ r → y ∈ Kb)
    (hKden : ∀ y ∈ Kb, b / 2 ≤ b + a * y.2) (hKx : ∀ y ∈ Kb, |y.2| ≤ Xb)
    (hfb : ∀ y ∈ Kb, |f y.1| ≤ Mf) (hgb : ∀ y ∈ Kb, |g y.1| ≤ Mf)
    (hLip : LipschitzOnWith L
      (reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin) Kb)
    (hL : 0 < (L : ℝ))
    (hMG : ∀ y ∈ Kb, ‖reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin y‖ ≤ MG)
    (hCF : (Mf + |D₀|) * (2 * Xb + (|w₀| + 1)) + 4 * ((Mf + |D₀|) * (2 * Xb + (|w₀| + 1)) +
      (Mf + |D₁|) * (Xb + (2 * Xb + (|w₀| + 1)))) ≤ CF) (hCF0 : 0 ≤ CF)
    (hMr : Mr = 2 * Mf + |D₀| + |D₁|) (hMr0 : 0 ≤ Mr) (hMY : MG + Mr * (|w₀| + 1) ≤ MY)
    (hMGY : MG ≤ MY)
    (he : e = (2 * MY * √ε + Mr * (|w₀| * Real.exp (-(b / (2 * ε) * √ε)) + 2 * ε * CF / b) /
      L) * Real.exp (L * T) + 2 * ε * CF / b)
    (her : e < r) (hCε : 2 * ε * CF / b < 1) (hr0 : 0 < r) :
    ∀ t ∈ Icc 0 T, ‖((z t).1, (z t).2.1 + (z t).2.2) - Y t‖ ≤ e ∧
      b / 2 ≤ b + a * ((z t).2.1 + (z t).2.2) ∧
      |(z t).2.1 - qss a b ((z t).2.1 + (z t).2.2)| ≤ |w₀| * Real.exp (-(b / (2 * ε) * t)) + e := by
  set RF := reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin with hRF
  set F := field f g D Sin D₀ D₁ a b ε with hF
  set W := |w₀| + 1 with hW
  have hKne : ∀ y ∈ Kb, b + a * y.2 ≠ 0 := fun y hy ↦
    (by linarith [hKden y hy] : (0 : ℝ) < b + a * y.2).ne'
  have hYc : ContinuousOn Y (Icc 0 T) := hY.continuousOn
  set xε : ℝ → ℝ := fun t ↦ (z t).2.1 + (z t).2.2 with hxε
  set Yε : ℝ → ℝ × ℝ := fun t ↦ ((z t).1, xε t) with hYε
  set wε : ℝ → ℝ := fun t ↦ (z t).2.1 - qss a b (xε t) with hwε
  have hd1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t ↦ (z t).1) (F (z t)).1 (Icc 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_fst' (hzε t ht)
  have hd2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t ↦ (z t).2.1) (F (z t)).2.1 (Icc 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_fst' (hasDerivWithinAt_snd' (hzε t ht))
  have hd3 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t ↦ (z t).2.2) (F (z t)).2.2 (Icc 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_snd' (hasDerivWithinAt_snd' (hzε t ht))
  have hdx : ∀ t ∈ Icc 0 T, HasDerivWithinAt xε ((F (z t)).2.1 + (F (z t)).2.2) (Icc 0 T) t :=
    fun t ht ↦ (hd2 t ht).add (hd3 t ht)
  have hdY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Yε
      ((F (z t)).1, (F (z t)).2.1 + (F (z t)).2.2) (Icc 0 T) t :=
    fun t ht ↦ (hd1 t ht).prodMk (hdx t ht)
  have hYεc : ContinuousOn Yε (Icc 0 T) := fun t ht ↦ (hdY t ht).continuousWithinAt
  have hxεc : ContinuousOn xε (Icc 0 T) := fun t ht ↦ (hdx t ht).continuousWithinAt
  have hwcont : ∀ t ∈ Icc 0 T, Yε t ∈ Kb → ContinuousWithinAt wε (Icc 0 T) t := by
    intro t ht hK
    have hne : b + a * xε t ≠ 0 := hKne _ hK
    have hq : ContinuousAt (fun y ↦ qss a b y) (xε t) := (hasDerivAt_qss hne).continuousAt
    exact (hd2 t ht).continuousWithinAt.sub (hq.comp_continuousWithinAt (hxεc t ht))
  set s : Set ℝ := {t | ‖Yε t - Y t‖ ≤ r ∧ |wε t| ≤ W} with hs
  -- The estimates on `[0, τ]` while the solution stays in the tube.
  have hest : ∀ τ ∈ Icc 0 T, Icc 0 τ ⊆ s → ∀ t ∈ Icc 0 τ,
      ‖Yε t - Y t‖ ≤ e ∧ |wε t| ≤ |w₀| * Real.exp (-(b / (2 * ε) * t)) + 2 * ε * CF / b := by
    intro τ hτ hsub
    have hτT : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    have hin : ∀ t ∈ Icc 0 τ, Yε t ∈ Kb := fun t ht ↦ htube t (hτT ht) _ (hsub ht).1
    have hwW : ∀ t ∈ Icc 0 τ, |wε t| ≤ W := fun t ht ↦ (hsub ht).2
    have hden : ∀ t ∈ Icc 0 τ, b / 2 ≤ b + a * xε t := fun t ht ↦ hKden _ (hin t ht)
    have hfS : ∀ t ∈ Icc 0 τ, |f (z t).1| ≤ Mf := fun t ht ↦ hfb _ (hin t ht)
    have hgS : ∀ t ∈ Icc 0 τ, |g (z t).1| ≤ Mf := fun t ht ↦ hgb _ (hin t ht)
    have hxB : ∀ t ∈ Icc 0 τ, |xε t| ≤ Xb := fun t ht ↦ hKx _ (hin t ht)
    have huB : ∀ t ∈ Icc 0 τ, |(z t).2.1| ≤ 2 * Xb + W := by
      intro t ht
      have h1 : (z t).2.1 = qss a b (xε t) + wε t := by simp only [hwε]; ring
      rw [h1]
      have h2 := abs_qss_le hb (hden t ht)
      have h3 := hwW t ht
      have h4 := hxB t ht
      have h5 := abs_add_le (qss a b (xε t)) (wε t)
      linarith
    have hvB : ∀ t ∈ Icc 0 τ, |(z t).2.2| ≤ Xb + (2 * Xb + W) := by
      intro t ht
      have h1 : (z t).2.2 = xε t - (z t).2.1 := by simp only [hxε]; ring
      rw [h1]
      have := abs_sub (xε t) (z t).2.1
      linarith [hxB t ht, huB t ht]
    have hzτ : ∀ t ∈ Icc 0 τ, HasDerivWithinAt z (F (z t)) (Icc 0 τ) t :=
      fun t ht ↦ (hzε t (hτT ht)).mono hτT
    have hfast := fast_estimate (C := CF) hε hb hzτ hden hfS hgS huB hvB hCF hCF0
    have hfast' : ∀ t ∈ Icc 0 τ, |wε t| ≤ |w₀| * Real.exp (-(b / (2 * ε) * t)) +
        2 * ε * CF / b := by
      intro t ht
      have h := hfast t ht
      rw [← hw0eq]
      exact h
    have hrem : ∀ t ∈ Icc 0 τ,
        ‖((F (z t)).1, (F (z t)).2.1 + (F (z t)).2.2) - RF (Yε t)‖ ≤ Mr * |wε t| := by
      intro t ht
      rw [hMr]
      exact norm_field_slow_sub_le ε (z t) (hKne _ (hin t ht)) (hfS t ht) (hgS t ht)
    have hspeed : ∀ t ∈ Icc 0 τ, ‖((F (z t)).1, (F (z t)).2.1 + (F (z t)).2.2)‖ ≤ MY := by
      intro t ht
      have h1 := hrem t ht
      have h2 := hMG _ (hin t ht)
      have h3 : Mr * |wε t| ≤ Mr * W := mul_le_mul_of_nonneg_left (hwW t ht) hMr0
      have h4 := norm_add_le (((F (z t)).1, (F (z t)).2.1 + (F (z t)).2.2) - RF (Yε t))
        (RF (Yε t))
      rw [sub_add_cancel] at h4
      linarith
    have hYin : ∀ t ∈ Icc 0 τ, Y t ∈ Kb := fun t ht ↦
      htube t (hτT ht) (Y t) (by rw [sub_self, norm_zero]; exact hr0.le)
    set η := Mr * (|w₀| * Real.exp (-(b / (2 * ε) * √ε)) + 2 * ε * CF / b) with hη
    have hη0 : 0 ≤ η := by positivity
    have hslow := slow_estimate (G := RF) (K := Kb) (L := L) (ε := ε) (η := η) hτ.1 hτ.2
      hL hη0 (fun t ht ↦ (hdY t (hτT ht)).mono hτT)
      (fun t ht ↦ (hY t (hτT ht)).mono hτT) hY0eq hin hYin hLip hMG hMGY hspeed
      (fun t ht hts ↦ by
        refine (hrem t ht).trans (mul_le_mul_of_nonneg_left ((hfast' t ht).trans ?_) hMr0)
        have hκ0 : 0 < b / (2 * ε) := by positivity
        have : Real.exp (-(b / (2 * ε) * t)) ≤ Real.exp (-(b / (2 * ε) * √ε)) :=
          Real.exp_le_exp.2 (by nlinarith)
        nlinarith [abs_nonneg w₀])
    refine fun t ht ↦ ⟨(hslow t ht).trans ?_, hfast' t ht⟩
    rw [he, hη]
    have h3 : 0 ≤ 2 * ε * CF / b := by positivity
    linarith
  -- Continuous induction: the solution never leaves the tube.
  have hclosed : IsClosed (s ∩ Icc 0 T) := by
    have hC1 : IsClosed (Icc 0 T ∩ (fun t ↦ ‖Yε t - Y t‖) ⁻¹' Iic r) :=
      ((hYεc.sub hYc).norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hC2 : IsClosed ((Icc 0 T ∩ (fun t ↦ ‖Yε t - Y t‖) ⁻¹' Iic r) ∩
        (fun t ↦ |wε t|) ⁻¹' Iic W) := by
      refine ContinuousOn.preimage_isClosed_of_isClosed (fun t ht ↦ ?_) hC1 isClosed_Iic
      exact ((hwcont t ht.1 (htube t ht.1 _ ht.2)).mono inter_subset_left).abs
    convert hC2 using 1
    ext t
    simp only [hs, mem_inter_iff, mem_preimage, mem_Iic]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h3, h1⟩, h2⟩, fun ⟨⟨h3, h1⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  have h0s : (0 : ℝ) ∈ s := by
    refine ⟨?_, ?_⟩
    · show ‖Yε 0 - Y 0‖ ≤ r
      rw [show Yε 0 = Y 0 from hY0eq, sub_self, norm_zero]; exact hr0.le
    · show |wε 0| ≤ W
      rw [show wε 0 = w₀ from hw0eq]; simp only [hW]; linarith
  have hstep : ∀ t ∈ Ico 0 T, Icc 0 t ⊆ s → s ∈ 𝓝[>] t := by
    intro t ht hsub
    have htT : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    obtain ⟨h1, h2⟩ := hest t ⟨ht.1, ht.2.le⟩ hsub t ⟨ht.1, le_rfl⟩
    have h1' : ‖Yε t - Y t‖ < r := h1.trans_lt her
    have h2' : |wε t| < W := by
      have hκ0 : 0 < b / (2 * ε) := by positivity
      have : Real.exp (-(b / (2 * ε) * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
      have : |w₀| * Real.exp (-(b / (2 * ε) * t)) ≤ |w₀| := by nlinarith [abs_nonneg w₀]
      simp only [hW]
      linarith
    have hK : Yε t ∈ Kb := htube t htT _ (hsub ⟨ht.1, le_rfl⟩).1
    have hc1 : ∀ᶠ t' in 𝓝[Icc 0 T] t, ‖Yε t' - Y t'‖ < r :=
      ((hYεc.sub hYc).norm t htT).eventually (gt_mem_nhds h1')
    have hc2 : ∀ᶠ t' in 𝓝[Icc 0 T] t, |wε t'| < W :=
      (hwcont t htT hK).abs.eventually (gt_mem_nhds h2')
    have hmem : Icc 0 T ∈ 𝓝[≥] t := Icc_mem_nhdsGE_of_mem ht
    have hle : 𝓝[>] t ≤ 𝓝[Icc 0 T] t :=
      (nhdsWithin_mono t Ioi_subset_Ici_self).trans (nhdsWithin_le_of_mem hmem)
    filter_upwards [hc1.filter_mono hle, hc2.filter_mono hle] with t' h1 h2
    exact ⟨h1.le, h2.le⟩
  have hall : Icc 0 T ⊆ s :=
    hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0s hstep
  intro t ht
  obtain ⟨h1, h2⟩ := hest T ⟨hT, le_rfl⟩ hall t ht
  have hK : Yε t ∈ Kb := htube t ht _ (hall ht).1
  refine ⟨h1, hKden _ hK, ?_⟩
  have h3 : 2 * ε * CF / b ≤ e := by
    rw [he]
    have : 0 ≤ (2 * MY * √ε + Mr * (|w₀| * Real.exp (-(b / (2 * ε) * √ε)) +
      2 * ε * CF / b) / L) * Real.exp (L * T) := by
      have hMY0 : 0 ≤ MY := (norm_nonneg _).trans
        ((hMG _ (htube 0 ⟨le_rfl, hT⟩ (Y 0) (by rw [sub_self, norm_zero]; exact hr0.le))).trans
          hMGY)
      positivity
    linarith
  have h2' : |wε t| ≤ |w₀| * Real.exp (-(b / (2 * ε) * t)) + 2 * ε * CF / b := h2
  simp only [hwε, hxε] at h2'
  linarith

/-- **The quantitative slow-fast estimate.** For continuously differentiable `f` and `g`,
`a, b > 0`, `u₀ + v₀ ≥ 0` and given solutions on `[0, T]` of the full model from
`(S₀, u₀, v₀)` and of the reduced model from the matching state `(S₀, u₀ + v₀)`, for small `ε`
the slow variables of the full solution are uniformly close to the reduced solution on `[0, T]`,
and the deviation from the slow manifold decays like `e^{-b t / (2 ε)}` up to a vanishing
error. -/
private theorem reduction_bound (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (ha : 0 < a)
    (hb : 0 < b) {S₀ u₀ v₀ T : ℝ} (hx₀ : 0 ≤ u₀ + v₀) {Y : ℝ → ℝ × ℝ}
    (hY : IsIntegralCurveOn Y
      (fun _ ↦ reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin) (Icc 0 T))
    (hY₀ : Y 0 = (S₀, u₀ + v₀)) {z : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hz : ∀ᶠ ε in 𝓝[>] 0, IsIntegralCurveOn (z ε) (fun _ ↦ field f g D Sin D₀ D₁ a b ε)
      (Icc 0 T) ∧ z ε 0 = (S₀, u₀, v₀)) :
    ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc 0 T,
      ‖((z ε t).1, (z ε t).2.1 + (z ε t).2.2) - Y t‖ ≤ E ε ∧
      b / 2 ≤ b + a * ((z ε t).2.1 + (z ε t).2.2) ∧
      |(z ε t).2.1 - qss a b ((z ε t).2.1 + (z ε t).2.2)| ≤
        |u₀ - qss a b (u₀ + v₀)| * Real.exp (-(b / (2 * ε) * t)) + E ε := by
  set RF := reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin with hRF
  set w₀ := u₀ - qss a b (u₀ + v₀) with hw₀
  rcases lt_or_ge T 0 with hT | hT
  · refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun ε t ht ↦ ?_⟩
    exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  -- The reduced solution: continuity, a bound, and `x̄ ≥ 0`.
  have hYc : ContinuousOn Y (Icc 0 T) := hY.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hYc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hxbar : ∀ t ∈ Icc 0 T, 0 ≤ (Y t).2 :=
    reduced_snd_nonneg hf.continuous hg.continuous ha hb hY (by rw [hY₀]; exact hx₀)
  -- The tube of radius `r` around the reduced solution lies in the box `Kb`.
  set r := min 1 (b / (2 * a)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r ≤ b / (2 * a) := min_le_right _ _
  set Kb : Set (ℝ × ℝ) := Icc (-M - 1) (M + 1) ×ˢ Icc (-(b / (2 * a))) (M + 1) with hKb
  have htube : ∀ t ∈ Icc 0 T, ∀ y : ℝ × ℝ, ‖y - Y t‖ ≤ r → y ∈ Kb := by
    intro t ht y hy
    have h1 : |y.1 - (Y t).1| ≤ r := (norm_fst_le (y - Y t)).trans hy
    have h2 : |y.2 - (Y t).2| ≤ r := (norm_snd_le (y - Y t)).trans hy
    have h3 : |(Y t).1| ≤ M := (norm_fst_le (Y t)).trans (hM t ht)
    have h4 : |(Y t).2| ≤ M := (norm_snd_le (Y t)).trans (hM t ht)
    have h5 := hxbar t ht
    rw [abs_le] at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hKden : ∀ y ∈ Kb, b / 2 ≤ b + a * y.2 := by
    intro y hy
    have : a * (-(b / (2 * a))) ≤ a * y.2 := mul_le_mul_of_nonneg_left hy.2.1 ha.le
    have e : a * (-(b / (2 * a))) = -(b / 2) := by field_simp
    linarith
  have hKne : ∀ y ∈ Kb, b + a * y.2 ≠ 0 := fun y hy ↦
    (by linarith [hKden y hy] : (0 : ℝ) < b + a * y.2).ne'
  have hKx : ∀ y ∈ Kb, |y.2| ≤ M + 1 + b / (2 * a) := by
    intro y hy
    have h1 := hy.2.1; have h2 := hy.2.2
    rw [abs_le]
    constructor <;> nlinarith [hM0, (by positivity : 0 ≤ b / (2 * a))]
  -- Bounds on `f`, `g` and on the reduced field over the box.
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
    (s := Icc (-M - 1) (M + 1))
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
    (s := Icc (-M - 1) (M + 1))
  set Mf := max (max Cf Cg) 0 with hMf
  have hMf0 : 0 ≤ Mf := le_max_right _ _
  have hfb : ∀ y ∈ Kb, |f y.1| ≤ Mf := fun y hy ↦
    ((hCf _ hy.1).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hgb : ∀ y ∈ Kb, |g y.1| ≤ Mf := fun y hy ↦
    ((hCg _ hy.1).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKcpt : IsCompact Kb := isCompact_Icc.prod isCompact_Icc
  have hKcvx : Convex ℝ Kb := (convex_Icc _ _).prod (convex_Icc _ _)
  have hRFc : ContDiffOn ℝ 1 RF Kb := by
    have hf1 : ContDiffOn ℝ 1 (fun y : ℝ × ℝ ↦ f y.1) Kb := (hf.comp contDiff_fst).contDiffOn
    have hg1 : ContDiffOn ℝ 1 (fun y : ℝ × ℝ ↦ g y.1) Kb := (hg.comp contDiff_fst).contDiffOn
    have hden : ContDiffOn ℝ 1 (fun y : ℝ × ℝ ↦ b + a * y.2) Kb :=
      contDiffOn_const.add (contDiffOn_const.mul contDiffOn_snd)
    have hμ : ContDiffOn ℝ 1 (fun y : ℝ × ℝ ↦ reducedGrowth f g a b y.1 y.2) Kb :=
      ((contDiffOn_const.mul hf1).add ((contDiffOn_const.mul contDiffOn_snd).mul hg1)).div hden
        hKne
    have hd : ContDiffOn ℝ 1 (fun y : ℝ × ℝ ↦ reducedRemoval a b D₀ D₁ y.2) Kb :=
      ((contDiffOn_const).add ((contDiffOn_const.mul contDiffOn_snd).mul contDiffOn_const)).div
        hden hKne
    exact ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst)).sub
      (hμ.mul contDiffOn_snd)).prodMk ((hμ.sub hd).mul contDiffOn_snd)
  obtain ⟨L, hL⟩ := hRFc.exists_lipschitzOnWith one_ne_zero hKcvx hKcpt
  obtain ⟨MG, hMG⟩ := hKcpt.exists_bound_of_continuousOn hRFc.continuousOn
  have hMG0 : 0 ≤ MG := (norm_nonneg _).trans
    (hMG _ (htube 0 ⟨le_rfl, hT⟩ (Y 0) (by rw [sub_self, norm_zero]; exact hr0.le)))
  -- The constants.
  set Xb := M + 1 + b / (2 * a) with hXb
  set W := |w₀| + 1 with hW
  set U := 2 * Xb + W with hU
  set V := Xb + U with hV
  set Xd := (Mf + |D₀|) * U + (Mf + |D₁|) * V with hXd
  set CF := (Mf + |D₀|) * U + 4 * Xd with hCF
  set Mr := 2 * Mf + |D₀| + |D₁| with hMr
  set MY := MG + Mr * W with hMY
  set L' : ℝ := (L : ℝ) + 1 with hL'
  have hL'0 : 0 < L' := by positivity
  have hLip : LipschitzOnWith (L + 1) RF Kb := hL.weaken (le_add_of_nonneg_right zero_le_one)
  have hXb0 : 0 ≤ Xb := by positivity
  have hW0 : 0 < W := by positivity
  have hU0 : 0 ≤ U := by positivity
  have hV0 : 0 ≤ V := by positivity
  have hXd0 : 0 ≤ Xd := by positivity
  have hCF0 : 0 ≤ CF := by positivity
  have hMr0 : 0 ≤ Mr := by positivity
  have hMY0 : 0 ≤ MY := by positivity
  have hMGY : MG ≤ MY := by simp only [hMY]; nlinarith
  clear_value Xb W U V Xd CF Mr MY L'
  set E : ℝ → ℝ := fun ε ↦ (2 * MY * √ε + Mr * (|w₀| * Real.exp (-(b / (2 * ε) * √ε)) +
      2 * ε * CF / b) / L') * Real.exp (L' * T) + 2 * ε * CF / b with hE
  have hElim : Tendsto E (𝓝[>] 0) (𝓝 0) := tendsto_errorBound hb
  clear_value E
  have hCFlim : Tendsto (fun ε : ℝ ↦ 2 * ε * CF / b) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((hid.const_mul 2).mul_const CF).div_const b
  refine ⟨E, hElim, ?_⟩
  filter_upwards [hz, hElim.eventually (gt_mem_nhds hr0), hCFlim.eventually (gt_mem_nhds one_pos),
    self_mem_nhdsWithin] with ε ⟨hzε, hz0⟩ hEr hCε hε
  have hz0' : (z ε 0).1 = S₀ ∧ (z ε 0).2.1 = u₀ ∧ (z ε 0).2.2 = v₀ := by rw [hz0]; simp
  have hcast : ((L + 1 : NNReal) : ℝ) = L' := by rw [hL']; push_cast; ring
  have hLip' : LipschitzOnWith (L + 1) RF Kb := hLip
  have hL1 : 0 < ((L + 1 : NNReal) : ℝ) := by rw [hcast]; exact hL'0
  refine bootstrap (L := L + 1) (Mf := Mf) (Xb := Xb) (CF := CF) (MG := MG) (MY := MY)
    (Mr := Mr) (w₀ := w₀) hε hb hT hzε hY ?_ ?_ htube hKden hKx hfb hgb hLip' hL1 hMG ?_ hCF0
    hMr hMr0 ?_ hMGY ?_ hEr hCε hr0
  · rw [hY₀, hz0'.1, hz0'.2.1, hz0'.2.2]
  · rw [hz0'.2.1, hz0'.2.2]
  · rw [hCF, hXd, hV, hU, hW]
  · rw [hMY, hW]
  · rw [hcast, hE]

/-- **The slow-fast reduction of the chemostat with flocculation, on a compact time interval.** Let
$f, g : \mathbb{R} \to \mathbb{R}$ be continuously differentiable on $\mathbb{R}$, let $a, b > 0$,
and let $D$, $S_{in}$, $D_0$, $D_1$ and $T$ be real numbers. For $\varepsilon > 0$, consider the
chemostat with flocculation, for substrate $S$, isolated biomass $u$ and biomass $v$ in flocs,

$$\dot S = D(S_{in} - S) - f(S)u - g(S)v,$$

$$\dot u = (f(S) - D_0)u - \frac{a}{\varepsilon}(u + v)u + \frac{b}{\varepsilon}v,$$

$$\dot v = (g(S) - D_1)v + \frac{a}{\varepsilon}(u + v)u - \frac{b}{\varepsilon}v,$$

and the reduced chemostat $\dot S = D(S_{in} - S) - \mu(S, x)x$, $\dot x = (\mu(S, x) - d(x))x$, for
substrate $S$ and total biomass $x$, with

$$\mu(S, x) = \frac{b f(S) + a x g(S)}{b + ax}, \qquad d(x) = \frac{b D_0 + a x D_1}{b + ax},$$

where a quotient by $0$ is read as $0$. Let $(S_0, u_0, v_0)$ be an initial state with
$u_0 + v_0 \ge 0$. Let $(\bar S, \bar x)$ solve the reduced chemostat on $[0, T]$ with
$(\bar S(0), \bar x(0)) = (S_0, u_0 + v_0)$, and, for every small enough $\varepsilon > 0$, let
$(S_\varepsilon, u_\varepsilon, v_\varepsilon)$ solve the chemostat with flocculation on $[0, T]$
with initial state $(S_0, u_0, v_0)$. A solution on $[0, T]$ is a curve whose derivative within
$[0, T]$ (one-sided at the ends) is the right-hand side at every time of $[0, T]$; the existence of
these solutions is assumed, not proved.

Then, as $\varepsilon \to 0^+$, $S_\varepsilon \to \bar S$ and
$u_\varepsilon + v_\varepsilon \to \bar x$ uniformly on $[0, T]$, and, for every $t_0 > 0$,
$u_\varepsilon \to p(\bar x)\bar x$ and $v_\varepsilon \to (1 - p(\bar x))\bar x$ uniformly on
$[t_0, T]$, where $p(x) = \frac{b}{b + ax}$.

Source: derived here, for [Fekih-Salem, Harmand, Lobry, Rapaport and Sari, *Extensions of the
chemostat model with flocculation* (§3, Theorem 3.1, (10)–(11),
p. 5)][fekihsalem2011flocculation] (not read; unverified), which states it there for $S_0 \ge 0$,
$u_0 > 0$ and $v_0 \ge 0$, without regularity assumptions on $f$ and $g$; the continuous
differentiability of $f$ and $g$ on all of $\mathbb{R}$ is a hypothesis added here. -/
theorem tendstoUniformlyOn_reduction (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (ha : 0 < a)
    (hb : 0 < b) {S₀ u₀ v₀ T : ℝ} (hx₀ : 0 ≤ u₀ + v₀) {Y : ℝ → ℝ × ℝ}
    (hY : IsIntegralCurveOn Y
      (fun _ ↦ reducedField (reducedGrowth f g a b) (reducedRemoval a b D₀ D₁) D Sin) (Icc 0 T))
    (hY₀ : Y 0 = (S₀, u₀ + v₀)) {z : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hz : ∀ᶠ ε in 𝓝[>] 0, IsIntegralCurveOn (z ε) (fun _ ↦ field f g D Sin D₀ D₁ a b ε)
      (Icc 0 T) ∧ z ε 0 = (S₀, u₀, v₀)) :
    TendstoUniformlyOn (fun ε t ↦ (z ε t).1) (fun t ↦ (Y t).1) (𝓝[>] 0) (Icc 0 T) ∧
      TendstoUniformlyOn (fun ε t ↦ (z ε t).2.1 + (z ε t).2.2) (fun t ↦ (Y t).2) (𝓝[>] 0)
        (Icc 0 T) ∧
      ∀ t₀, 0 < t₀ →
        TendstoUniformlyOn (fun ε t ↦ (z ε t).2.1)
          (fun t ↦ isolatedFraction a b (Y t).2 * (Y t).2) (𝓝[>] 0) (Icc t₀ T) ∧
        TendstoUniformlyOn (fun ε t ↦ (z ε t).2.2)
          (fun t ↦ (1 - isolatedFraction a b (Y t).2) * (Y t).2) (𝓝[>] 0) (Icc t₀ T) := by
  obtain ⟨E, hE, hev⟩ := reduction_bound hf hg ha hb hx₀ hY hY₀ hz
  have hxbar : ∀ t ∈ Icc 0 T, 0 ≤ (Y t).2 :=
    reduced_snd_nonneg hf.continuous hg.continuous ha hb hY (by rw [hY₀]; exact hx₀)
  set w₀ := u₀ - qss a b (u₀ + v₀)
  refine ⟨?_, ?_, fun t₀ ht₀ ↦ ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hev, hE.eventually (gt_mem_nhds hη)] with ε h hEη t ht
    rw [Real.dist_eq, abs_sub_comm]
    exact ((norm_fst_le _).trans (h t ht).1).trans_lt hEη
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hev, hE.eventually (gt_mem_nhds hη)] with ε h hEη t ht
    rw [Real.dist_eq, abs_sub_comm]
    exact ((norm_snd_le _).trans (h t ht).1).trans_lt hEη
  -- The isolated and flocculated biomass, away from the initial layer.
  have hexp : Tendsto (fun ε ↦ Real.exp (-(b / (2 * ε) * t₀))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < b * t₀ / 2)
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    field_simp
  have hB : Tendsto (fun ε ↦ |w₀| * Real.exp (-(b / (2 * ε) * t₀)) + 6 * E ε) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using (hexp.const_mul |w₀|).add (hE.const_mul 6)
  have hbound : ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc t₀ T,
      |(z ε t).2.1 - qss a b (Y t).2| ≤ |w₀| * Real.exp (-(b / (2 * ε) * t₀)) + 5 * E ε ∧
      |(z ε t).2.1 + (z ε t).2.2 - (Y t).2| ≤ E ε := by
    filter_upwards [hev, self_mem_nhdsWithin] with ε h hε t ht
    have htI : t ∈ Icc 0 T := ⟨ht₀.le.trans ht.1, ht.2⟩
    obtain ⟨h1, h2, h3⟩ := h t htI
    have hx : |(z ε t).2.1 + (z ε t).2.2 - (Y t).2| ≤ E ε := (norm_snd_le _).trans h1
    refine ⟨?_, hx⟩
    have hyden : b / 2 ≤ b + a * (Y t).2 := by nlinarith [hxbar t htI]
    have hq := abs_qss_sub_le hb h2 hyden
    have hε' : (0 : ℝ) < ε := hε
    have hexpt : Real.exp (-(b / (2 * ε) * t)) ≤ Real.exp (-(b / (2 * ε) * t₀)) :=
      Real.exp_le_exp.2 (by have : 0 < b / (2 * ε) := by positivity
                            nlinarith [ht.1])
    have := abs_sub_le (z ε t).2.1 (qss a b ((z ε t).2.1 + (z ε t).2.2)) (qss a b (Y t).2)
    nlinarith [abs_nonneg w₀]
  refine ⟨?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hbound, hB.eventually (gt_mem_nhds hη), hev] with ε h hBη hev' t ht
    rw [Real.dist_eq, abs_sub_comm, ← qss_eq]
    have hE0 : 0 ≤ E ε := (norm_nonneg _).trans ((hev' t ⟨ht₀.le.trans ht.1, ht.2⟩).1)
    linarith [(h t ht).1]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hbound, hB.eventually (gt_mem_nhds hη), hev] with ε h hBη hev' t ht
    rw [Real.dist_eq, abs_sub_comm]
    have e : (z ε t).2.2 - (1 - isolatedFraction a b (Y t).2) * (Y t).2 =
        ((z ε t).2.1 + (z ε t).2.2 - (Y t).2) - ((z ε t).2.1 - qss a b (Y t).2) := by
      rw [qss_eq]; ring
    rw [e]
    have hE0 : 0 ≤ E ε := (norm_nonneg _).trans ((hev' t ⟨ht₀.le.trans ht.1, ht.2⟩).1)
    have := abs_sub ((z ε t).2.1 + (z ε t).2.2 - (Y t).2) ((z ε t).2.1 - qss a b (Y t).2)
    linarith [(h t ht).1, (h t ht).2]

end Reduction

end Domains.Biology.Dynamics.ChemostatFlocculation
