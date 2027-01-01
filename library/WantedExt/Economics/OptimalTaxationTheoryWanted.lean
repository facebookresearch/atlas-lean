/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Wanted: optimal taxation theory

Ramsey's inverse elasticity rule, Diamond–Mirrlees production efficiency, Mirrlees's
optimal nonlinear income tax, Atkinson–Stiglitz uniform commodity taxation (Laroque's
domination form) and the Chamley–Judd zero long-run capital income tax.
-/

set_option autoImplicit false

namespace WantedExt.Economics.OptimalTaxationTheoryWanted

open MeasureTheory Filter

-- Partial derivative of F in its first argument.
private noncomputable def partialFst (F : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  deriv (fun a' => F a' b) a

-- Partial derivative of F in its second argument.
private noncomputable def partialSnd (F : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  deriv (fun b' => F a b') b

-- Ramsey consumer surplus.
private noncomputable def consumerSurplus {m : ℕ} (u x : Fin m → ℝ → ℝ) (q : Fin m → ℝ) :
    ℝ :=
  ∑ i, (u i (x i (q i)) - q i * x i (q i))

-- Commodity-tax revenue.
private noncomputable def commodityTaxRevenue {m : ℕ} (x : Fin m → ℝ → ℝ) (p t : Fin m → ℝ) :
    ℝ :=
  ∑ i, t i * x i (p i + t i)

-- Price elasticity of demand.
private noncomputable def priceElasticity (x : ℝ → ℝ) (q : ℝ) : ℝ :=
  -(q * deriv x q) / x q

-- Diamond–Mirrlees social welfare as a function of consumer prices.
private noncomputable def socialWelfare {m H : ℕ} (W : (Fin H → ℝ) → ℝ)
    (V : Fin H → (Fin m → ℝ) → ℝ) (q : Fin m → ℝ) : ℝ :=
  W fun h => V h q

/-- **Ramsey's optimal commodity taxation rule, as a statement to prove.** Let $m$ goods have
producer prices $p_i > 0$, and let a representative consumer have quasi-linear, additively separable
utility $x_0 + \sum_i u_i(x_i)$, where each $u_i$ is twice continuously differentiable on
$(0, \infty)$ with $u_i'' < 0$ there. For each good $i$ let $O_i \subseteq (0, \infty)$ be open, and
let the demand $x_i$ satisfy, for every $q \in O_i$, $x_i(q) > 0$, $x_i$ differentiable at $q$, and
$u_i'(x_i(q)) = q$. Write $S(q) = \sum_i \big(u_i(x_i(q_i)) - q_i x_i(q_i)\big)$ for consumer
surplus and $R(t) = \sum_i t_i x_i(p_i + t_i)$ for commodity-tax revenue. Let $\bar R > 0$, and let
$t^*$ satisfy $p_i + t^*_i \in O_i$ for every $i$ and $R(t^*) \ge \bar R$ and maximize $S(p + t)$
among all $t$ with $p_i + t_i \in O_i$ for every $i$ and $R(t) \ge \bar R$. Then there is
$\theta \in (0, 1]$ such that, for every good $i$,
$$\frac{t^*_i}{p_i + t^*_i} = \frac{\theta}{\varepsilon_i}, \qquad
\varepsilon_i = -\frac{q_i\, x_i'(q_i)}{x_i(q_i)} \text{ at } q_i = p_i + t^*_i .$$

Source: F. P. Ramsey, *A Contribution to the Theory of Taxation*, The Economic Journal
37(145) (1927), 47–61, https://doi.org/10.2307/2222721; Part III, Section 15, equations (11)
and (12), pp. 55–56. -/
public theorem_wanted ramsey_inverse_elasticity_rule
    {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 < p i)
    (u : Fin m → ℝ → ℝ) (hu : ∀ i, ContDiffOn ℝ 2 (u i) (Set.Ioi 0))
    (hu₂ : ∀ i, ∀ y, 0 < y → deriv (deriv (u i)) y < 0)
    (x : Fin m → ℝ → ℝ) (O : Fin m → Set ℝ) (hO : ∀ i, IsOpen (O i))
    (hOpos : ∀ i, O i ⊆ Set.Ioi 0)
    (hx : ∀ i, ∀ q ∈ O i,
      0 < x i q ∧ DifferentiableAt ℝ (x i) q ∧ deriv (u i) (x i q) = q)
    (Rbar : ℝ) (hRbar : 0 < Rbar) (tStar : Fin m → ℝ)
    (hmem : ∀ i, p i + tStar i ∈ O i)
    (hfeas : Rbar ≤ commodityTaxRevenue x p tStar)
    (hopt : ∀ t : Fin m → ℝ, (∀ i, p i + t i ∈ O i) →
      Rbar ≤ commodityTaxRevenue x p t →
      consumerSurplus u x (p + t) ≤ consumerSurplus u x (p + tStar)) :
    ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      tStar i / (p i + tStar i) = θ / priceElasticity (x i) (p i + tStar i)

/-- **Diamond–Mirrlees production efficiency theorem, as a statement to prove.** Diamond and
Mirrlees (1971, Section IV, Lemma 1 and Theorem 4; not read; unverified) state that, at an optimum
of social welfare over consumer prices at which some price change would raise welfare, aggregate
production is on the frontier of the production set and is supported by prices that public and
private producers both face. The statement to prove here: let $W : \mathbb{R}^H \to \mathbb{R}$ be
strictly increasing for the coordinatewise order, let each indirect utility
$V^h : \mathbb{R}^m \to \mathbb{R}$ be continuous, let net demand
$X : \mathbb{R}^m \to \mathbb{R}^m$ be continuous, and write $\Phi(q) = W(V^1(q), \dots, V^H(q))$.
Let $Y \subseteq \mathbb{R}^m$ and let $q^*$ satisfy $X(q^*) \in Y$ and $\Phi(q) \le \Phi(q^*)$ for
every $q$ with $X(q) \in Y$. Suppose there are a good $k$ and $\delta > 0$ such that lowering
$q^*_k$ by any $s \in (0, \delta)$, with the other prices fixed, strictly raises $\Phi$. Then:
(1) $X(q^*)$ lies in the topological boundary of $Y$;
(2) if $Y$ is convex, there is $\pi \ne 0$ with $\pi \cdot y \le \pi \cdot X(q^*)$ for every
$y \in Y$;
(3) for every $\pi \ne 0$ with $\pi \cdot y \le \pi \cdot X(q^*)$ for every $y \in Y$: if
$Y = Y_{\mathrm{pub}} + Y_{\mathrm{priv}}$, where $Y_{\mathrm{priv}}$ is convex and
$c y \in Y_{\mathrm{priv}}$ for all $y \in Y_{\mathrm{priv}}$ and $c \ge 0$, and if
$X(q^*) = y_{\mathrm{pub}} + y_{\mathrm{priv}}$ with $y_{\mathrm{pub}} \in Y_{\mathrm{pub}}$
and $y_{\mathrm{priv}} \in Y_{\mathrm{priv}}$, then $y_{\mathrm{pub}}$ maximizes $\pi \cdot y$
over $Y_{\mathrm{pub}}$, $y_{\mathrm{priv}}$ maximizes $\pi \cdot y$ over
$Y_{\mathrm{priv}}$, $\pi \cdot y_{\mathrm{priv}} = 0$, and, for every $c > 0$, the vector
$c \pi$ is nonzero and supports both $Y_{\mathrm{pub}}$ at $y_{\mathrm{pub}}$ and
$Y_{\mathrm{priv}}$ at $y_{\mathrm{priv}}$, with zero private profit.

Source: P. A. Diamond and J. A. Mirrlees, *Optimal Taxation and Public Production I:
Production Efficiency*, The American Economic Review 61(1) (1971), 8–27,
https://www.jstor.org/stable/1910538; Section IV, Lemma 1 and Theorem 4 (not read;
unverified). -/
public theorem_wanted diamond_mirrlees_production_efficiency
    {m H : ℕ} (W : (Fin H → ℝ) → ℝ) (hW : StrictMono W)
    (V : Fin H → (Fin m → ℝ) → ℝ) (hV : ∀ h, Continuous (V h))
    (X : (Fin m → ℝ) → Fin m → ℝ) (hX : Continuous X)
    (Y : Set (Fin m → ℝ)) (qStar : Fin m → ℝ) (hfeas : X qStar ∈ Y)
    (hopt : ∀ q, X q ∈ Y → socialWelfare W V q ≤ socialWelfare W V qStar)
    (k : Fin m) (hk : ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      socialWelfare W V qStar <
        socialWelfare W V (Function.update qStar k (qStar k - s))) :
    X qStar ∈ frontier Y ∧
    (Convex ℝ Y → ∃ sp : Fin m → ℝ, sp ≠ 0 ∧
      ∀ y ∈ Y, dotProduct sp y ≤ dotProduct sp (X qStar)) ∧
    ∀ sp : Fin m → ℝ, sp ≠ 0 → (∀ y ∈ Y, dotProduct sp y ≤ dotProduct sp (X qStar)) →
      ∀ (Ypub Ypriv : Set (Fin m → ℝ)) (ypub ypriv : Fin m → ℝ),
      (∀ y, y ∈ Y ↔ ∃ a ∈ Ypub, ∃ b ∈ Ypriv, y = a + b) →
      Convex ℝ Ypriv → (∀ y ∈ Ypriv, ∀ c : ℝ, 0 ≤ c → c • y ∈ Ypriv) →
      ypub ∈ Ypub → ypriv ∈ Ypriv → X qStar = ypub + ypriv →
      (∀ y ∈ Ypub, dotProduct sp y ≤ dotProduct sp ypub) ∧
      (∀ y ∈ Ypriv, dotProduct sp y ≤ dotProduct sp ypriv) ∧
      dotProduct sp ypriv = 0 ∧
      ∀ c : ℝ, 0 < c → c • sp ≠ 0 ∧
        (∀ y ∈ Ypub, dotProduct (c • sp) y ≤ dotProduct (c • sp) ypub) ∧
        (∀ y ∈ Ypriv, dotProduct (c • sp) y ≤ dotProduct (c • sp) ypriv) ∧
        dotProduct (c • sp) ypriv = 0

-- Incentive compatibility of an allocation on the skill set N.
private def IsIncentiveCompatible (u : ℝ → ℝ → ℝ) (N : Set ℝ) (x z : ℝ → ℝ) : Prop :=
  ∀ n ∈ N, ∀ m ∈ N, u (x m) (z m / n) ≤ u (x n) (z n / n)

-- Absolute continuity on every closed bounded interval contained in N.
private def LocallyAbsolutelyContinuousOn (U : ℝ → ℝ) (N : Set ℝ) : Prop :=
  ∀ c d, Set.Icc c d ⊆ N → ∀ ε > 0, ∃ δ > 0, ∀ (k : ℕ) (a b : Fin k → ℝ),
    (∀ i, c ≤ a i ∧ a i ≤ b i ∧ b i ≤ d) →
    Pairwise (fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) →
    ∑ i, (b i - a i) < δ → ∑ i, |U (b i) - U (a i)| < ε

-- Slope of a type-n indifference curve in the (z, x) plane.
private noncomputable def earningsSlope (u : ℝ → ℝ → ℝ) (n z x : ℝ) : ℝ :=
  -partialSnd u x (z / n) / (n * partialFst u x (z / n))

-- The schedule T implements the allocation (x, z) on N.
private def ImplementsSchedule (u : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (N : Set ℝ) (x z : ℝ → ℝ) :
    Prop :=
  ∀ n ∈ N, x n = z n - T (z n) ∧ 0 ≤ z n ∧
    ∀ z' : ℝ, 0 ≤ z' → u (z' - T z') (z' / n) ≤ u (x n) (z n / n)

-- The allocation (x, z) solves the Mirrlees problem for G, f and Rbar.
private def IsOptimalIncomeTaxAllocation (u : ℝ → ℝ → ℝ) (G f : ℝ → ℝ) (N : Set ℝ)
    (Rbar : ℝ) (x z : ℝ → ℝ) : Prop :=
  let adm : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun x' z' =>
    IsIncentiveCompatible u N x' z' ∧ (∀ n ∈ N, 0 ≤ z' n) ∧
    Integrable (fun n => G (u (x' n) (z' n / n)) * f n) ((volume : Measure ℝ).restrict N) ∧
    Integrable (fun n => (z' n - x' n) * f n) ((volume : Measure ℝ).restrict N) ∧
    Rbar ≤ ∫ n in N, (z' n - x' n) * f n
  adm x z ∧ ∀ x' z', adm x' z' →
    ∫ n in N, G (u (x' n) (z' n / n)) * f n ≤ ∫ n in N, G (u (x n) (z n / n)) * f n

/-- **Mirrlees's optimal nonlinear income taxation theorem, as a statement to prove.** Let the skill
set $N$ be an interval of positive reals with nonempty interior. Let the utility $u(x, y)$ of
consumption $x$ and labor $y$ be defined on all of $\mathbb{R}^2$, twice continuously differentiable
and concave there, with $u_x > 0$ and $u_y < 0$ everywhere, and with consumption normal: for each
$x$, $-u_y(x, y)/u_x(x, y)$ is nondecreasing in $y$. Assume the single-crossing condition: for every
$x$ and every $z \ge 0$, the slope $-u_y(x, z/n)/(n\, u_x(x, z/n))$ is strictly decreasing in $n$ on
$N$; following Mirrlees (1971, Section 4, Assumption (B)), this condition is stated separately. An
allocation $n \mapsto (x(n), z(n))$ is incentive compatible on $N$ if
$u(x(m), z(m)/n) \le u(x(n), z(n)/n)$ for all $n, m \in N$.

(1) Every incentive-compatible allocation with $z(n) \ge 0$ for all $n \in N$ has $z$
nondecreasing on $N$; its utility profile $U(n) = u(x(n), z(n)/n)$ is absolutely continuous
on every closed bounded interval contained in $N$; and
$U'(n) = -(z(n)/n^2)\, u_y(x(n), z(n)/n)$ for almost every $n \in N$.

(2) Mirrlees (1971, Section 5, Proposition 3; not read; unverified) states that the marginal tax
rate of an optimal schedule lies between 0 and 1. The statement to prove here is for utilities
that are quasilinear in consumption: for this part only, assume that $u(x, y) = x + u(0, y)$ for
every $x$ and every $y \ge 0$. With normal consumption alone, even uniform skills and linear
welfare do not rule out marginal subsidies: for $G$ the identity, the uniform density on a suitable
short interval $N$ around $2$ and
$u(x, y) = x - y - \log(1 + e^{3y - x - 2}) - \log(1 + e^{y - 1})$, some optimal schedule for a
suitable revenue requirement has $T' < 0$ at $z(n)$ for every $n$ in the interior of $N$. Let the
welfare function $G$ be strictly increasing and concave, let the skill density $f$ be a probability
density on $N$, continuous on $N$ with $f > 0$ on $N$ and $\int_N f = 1$, and let $\bar R$ be a
revenue requirement. The lower bound can fail when $f$ is not integrable near the lower end of
$N$: for $N = (1, 2)$, $f(n) = (n - 1)^{-2}$, $G$ the identity and $u(x, y) = x - y - y^2 / 2$ for
$y \ge 0$, some optimal schedules have $T' < 0$ at every $z(n)$. Let $(x, z)$ solve the Mirrlees
problem for $G$, $f$ and $\bar R$: it is incentive compatible with $z \ge 0$ on $N$, the functions
$n \mapsto G(u(x(n), z(n)/n)) f(n)$ and $n \mapsto (z(n) - x(n)) f(n)$ are integrable on $N$,
$\int_N (z - x) f \ge \bar R$, and $\int_N G(u(x(n), z(n)/n)) f(n)\, dn$ is largest among all
allocations with these properties. Let the tax schedule $T$ implement $(x, z)$: for every $n \in N$,
$x(n) = z(n) - T(z(n))$, $z(n) \ge 0$, and $u(z' - T(z'), z'/n) \le u(x(n), z(n)/n)$ for every
$z' \ge 0$. Then $0 \le T'(z(n)) \le 1$ for almost every $n \in N$ such that $z(n) > 0$ and $T$ is
differentiable at $z(n)$.

Sources: J. A. Mirrlees, *An Exploration in the Theory of Optimum Income Taxation*, The
Review of Economic Studies 38(2) (1971), 175–208, https://doi.org/10.2307/2296779; Section 2,
pp. 176–177, for the model; Section 4, Assumption (B), for single crossing; Section 4,
Theorem 1, pp. 182–183, for part (1); Section 4, Theorem 2, pp. 183–184, for the necessary
conditions behind part (2); Section 5, Proposition 3, for the bounds on the marginal rate in
part (2) (not read; unverified). -/
public theorem_wanted mirrlees_optimal_nonlinear_income_tax
    (N : Set ℝ) (hN : N.OrdConnected) (hNpos : N ⊆ Set.Ioi 0)
    (hNint : (interior N).Nonempty)
    (u : ℝ → ℝ → ℝ) (hu : ContDiff ℝ 2 (fun v : ℝ × ℝ => u v.1 v.2))
    (hux : ∀ a b, 0 < partialFst u a b) (huy : ∀ a b, partialSnd u a b < 0)
    (hconc : ConcaveOn ℝ Set.univ (fun v : ℝ × ℝ => u v.1 v.2))
    (hnormal : ∀ a, Monotone (fun b => -partialSnd u a b / partialFst u a b))
    (hsc : ∀ z a, 0 ≤ z → StrictAntiOn (fun n => earningsSlope u n z a) N) :
    (∀ x z : ℝ → ℝ, IsIncentiveCompatible u N x z → (∀ n ∈ N, 0 ≤ z n) →
      MonotoneOn z N ∧
      LocallyAbsolutelyContinuousOn (fun n => u (x n) (z n / n)) N ∧
      ∀ᵐ n ∂((volume : Measure ℝ).restrict N),
        HasDerivAt (fun n' => u (x n') (z n' / n'))
          (-(z n / n ^ 2) * partialSnd u (x n) (z n / n)) n) ∧
    ∀ (G f : ℝ → ℝ) (Rbar : ℝ) (T x z : ℝ → ℝ),
      (∀ a b : ℝ, 0 ≤ b → u a b = a + u 0 b) → StrictMono G →
      ConcaveOn ℝ Set.univ G → (∀ n ∈ N, 0 < f n) → ContinuousOn f N →
      IntegrableOn f N → (∫ n in N, f n) = 1 →
      IsOptimalIncomeTaxAllocation u G f N Rbar x z → ImplementsSchedule u T N x z →
      ∀ᵐ n ∂((volume : Measure ℝ).restrict N), 0 < z n → DifferentiableAt ℝ T (z n) →
        0 ≤ deriv T (z n) ∧ deriv T (z n) ≤ 1

-- Budget set of the Atkinson–Stiglitz economy.
private def InBudget {m : ℕ} (p t : Fin m → ℝ) (T : ℝ → ℝ) (x : Fin m → ℝ) (z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ z ∧ dotProduct (p + t) x ≤ z - T z

-- Admissible tax pair with optimal choices and integrable revenue of at least Rbar.
private def IsAdmissibleTaxPair {m : ℕ} (p : Fin m → ℝ) (g : (Fin m → ℝ) → ℝ)
    (uhat : ℝ → ℝ → ℝ) (N : Set ℝ) (fd : ℝ → ℝ) (Rbar : ℝ) (T : ℝ → ℝ) (t : Fin m → ℝ)
    (x : ℝ → Fin m → ℝ) (z : ℝ → ℝ) : Prop :=
  (∀ j, 0 < p j + t j) ∧
  (∀ n ∈ N, InBudget p t T (x n) (z n) ∧ ∀ x' z', InBudget p t T x' z' →
    uhat (g x') (z' / n) ≤ uhat (g (x n)) (z n / n)) ∧
  Integrable (fun n => (T (z n) + dotProduct t (x n)) * fd n)
    ((volume : Measure ℝ).restrict N) ∧
  Rbar ≤ ∫ n in N, (T (z n) + dotProduct t (x n)) * fd n

-- Welfare-optimal admissible tuple for a welfare functional of utility profiles.
private def IsWelfareOptimal {m : ℕ} (p : Fin m → ℝ) (g : (Fin m → ℝ) → ℝ)
    (uhat : ℝ → ℝ → ℝ) (N : Set ℝ) (fd : ℝ → ℝ) (Rbar : ℝ) (Wf : (ℝ → ℝ) → ℝ)
    (T : ℝ → ℝ) (t : Fin m → ℝ) (x : ℝ → Fin m → ℝ) (z : ℝ → ℝ) : Prop :=
  IsAdmissibleTaxPair p g uhat N fd Rbar T t x z ∧
  ∀ (T' : ℝ → ℝ) (t' : Fin m → ℝ) (x' : ℝ → Fin m → ℝ) (z' : ℝ → ℝ),
    IsAdmissibleTaxPair p g uhat N fd Rbar T' t' x' z' →
    Wf (N.indicator fun n => uhat (g (x' n)) (z' n / n)) ≤
      Wf (N.indicator fun n => uhat (g (x n)) (z n / n))

/-- **Atkinson–Stiglitz uniform commodity taxation theorem (Laroque's domination form), as a
statement to prove.** Let producer prices $p \in \mathbb{R}^m$ have $p_i > 0$ for every $i$. Let
utility be $\hat u(g(x), y)$, where the subutility $g : \mathbb{R}^m \to \mathbb{R}$ is continuous
and locally nonsatiated (for every $x \ge 0$ and $\varepsilon > 0$ there is $x' \ge 0$ with
$\max_i |x'_i - x_i| < \varepsilon$ and $g(x') > g(x)$), and $\hat u$ is strictly increasing in its
first argument. Let the skill set $N \subseteq (0, \infty)$ be measurable, let the skill density $f$
satisfy $f \ge 0$ on $N$, and let $\bar R$ be a revenue requirement. Under an income tax $T$ and
commodity taxes $t$, the budget set is the set of pairs $(x, z)$ with $x \ge 0$, $z \ge 0$ and
$(p + t) \cdot x \le z - T(z)$. A tuple $(T, t, x, z)$, with choices $n \mapsto (x(n), z(n))$, is
admissible if $p_i + t_i > 0$ for every $i$, for every $n \in N$ the choice $(x(n), z(n))$ lies in
the budget set and maximizes $\hat u(g(x'), z'/n)$ over it, and the revenue
$n \mapsto (T(z(n)) + t \cdot x(n)) f(n)$ is integrable on $N$ with integral at least $\bar R$. Let
$(T, t, x, z)$ be admissible, with $x$ and $z$ measurable and with $n \mapsto z(n) f(n)$ and
$n \mapsto (p \cdot x(n)) f(n)$ integrable on $N$. Then there is an income tax $\tilde T$ such that:
(1) for every $n \in N$, some bundle in the budget set of $(\tilde T, 0)$ at earnings $z(n)$
gives type $n$ the utility $\hat u(g(x(n)), z(n)/n)$, no pair in that budget set gives type
$n$ more, and $\tilde T(z(n)) \ge T(z(n)) + t \cdot x(n)$;
(2) $n \mapsto \tilde T(z(n)) f(n)$ is integrable on $N$, and
$\int_N \tilde T(z(n)) f(n)\, dn \ge \int_N (T(z(n)) + t \cdot x(n)) f(n)\, dn$;
(3) for every welfare functional $W$ of utility profiles (extended by zero outside $N$), if
$(T, t, x, z)$ maximizes $W$ among admissible tuples, then so does $(\tilde T, 0, \tilde x, z)$
for some choice of bundles $\tilde x$.

Sources: A. B. Atkinson and J. E. Stiglitz, *The design of tax structure: Direct versus
indirect taxation*, Journal of Public Economics 6(1–2) (1976), 55–75,
https://doi.org/10.1016/0047-2727(76)90041-4; the result stated after equation (21), p. 68.
G. Laroque, *Indirect taxation is superfluous under separability and taste homogeneity: A
simple proof*, Economics Letters 87(1) (2005), 141–144,
https://doi.org/10.1016/j.econlet.2004.10.010; Theorem 1 (not read; unverified). -/
public theorem_wanted atkinson_stiglitz_laroque_domination
    {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 < p i)
    (g : (Fin m → ℝ) → ℝ) (hg : Continuous g)
    (hlns : ∀ x, 0 ≤ x → ∀ ε > 0, ∃ x', 0 ≤ x' ∧ ‖x' - x‖ < ε ∧ g x < g x')
    (uhat : ℝ → ℝ → ℝ) (huhat : ∀ y, StrictMono (fun a => uhat a y))
    (N : Set ℝ) (hN : N ⊆ Set.Ioi 0) (hNm : MeasurableSet N)
    (fd : ℝ → ℝ) (hfd : ∀ n ∈ N, 0 ≤ fd n) (Rbar : ℝ)
    (T : ℝ → ℝ) (t : Fin m → ℝ)
    (xc : ℝ → Fin m → ℝ) (zc : ℝ → ℝ) (hxc : Measurable xc) (hzc : Measurable zc)
    (hadm : IsAdmissibleTaxPair p g uhat N fd Rbar T t xc zc)
    (hzi : Integrable (fun n => zc n * fd n) ((volume : Measure ℝ).restrict N))
    (hxi : Integrable (fun n => dotProduct p (xc n) * fd n)
      ((volume : Measure ℝ).restrict N)) :
    ∃ Ttil : ℝ → ℝ, (∀ n ∈ N,
      (∃ x, InBudget p 0 Ttil x (zc n) ∧
        uhat (g x) (zc n / n) = uhat (g (xc n)) (zc n / n)) ∧
      (∀ x z, InBudget p 0 Ttil x z → uhat (g x) (z / n) ≤ uhat (g (xc n)) (zc n / n)) ∧
      T (zc n) + dotProduct t (xc n) ≤ Ttil (zc n)) ∧
    Integrable (fun n => Ttil (zc n) * fd n) ((volume : Measure ℝ).restrict N) ∧
    (∫ n in N, (T (zc n) + dotProduct t (xc n)) * fd n) ≤
      (∫ n in N, Ttil (zc n) * fd n) ∧
    ∀ Wf : (ℝ → ℝ) → ℝ, IsWelfareOptimal p g uhat N fd Rbar Wf T t xc zc →
      ∃ xt : ℝ → Fin m → ℝ, IsWelfareOptimal p g uhat N fd Rbar Wf Ttil 0 xt zc

-- Chamley's pseudo-utility W(c, l) = U(c, l) + Φ (U_c c + U_l l).
private noncomputable def pseudoUtility (U : ℝ → ℝ → ℝ) (Φ : ℝ) (c l : ℝ) : ℝ :=
  U c l + Φ * (partialFst U c l * c + partialSnd U c l * l)

-- Discounted welfare of a flow w.
private noncomputable def discountedWelfare (ρ : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ici 0, Real.exp (-(ρ * s)) * w s

-- A competitive equilibrium of Chamley's economy from (k₀, b₀).
private def IsChamleyEquilibrium (ρ τbar k₀ b₀ : ℝ) (U F : ℝ → ℝ → ℝ)
    (g c l k τk τl bd : ℝ → ℝ) : Prop :=
  k 0 = k₀ ∧ bd 0 = b₀ ∧ (∀ s, 0 ≤ s →
    HasDerivAt k (F (k s) (l s) - c s - g s) s ∧
    HasDerivAt (fun r => partialFst U (c r) (l r))
      (partialFst U (c s) (l s) * (ρ - (1 - τk s) * partialFst F (k s) (l s))) s ∧
    -partialSnd U (c s) (l s) =
      partialFst U (c s) (l s) * ((1 - τl s) * partialSnd F (k s) (l s)) ∧
    HasDerivAt (fun r => k r + bd r)
      ((1 - τk s) * partialFst F (k s) (l s) * (k s + bd s) +
        (1 - τl s) * partialSnd F (k s) (l s) * l s - c s) s ∧
    HasDerivAt bd ((1 - τk s) * partialFst F (k s) (l s) * bd s + g s -
      τk s * partialFst F (k s) (l s) * k s - τl s * partialSnd F (k s) (l s) * l s) s ∧
    τk s ≤ τbar) ∧
  Tendsto (fun s => Real.exp (-(ρ * s)) * partialFst U (c s) (l s) * (k s + bd s)) atTop
    (nhds 0) ∧
  MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * U (c s) (l s)) (Set.Ici 0) ∧
  ∀ c' l' a' : ℝ → ℝ, a' 0 = k₀ + b₀ →
    (∀ s, 0 ≤ s → 0 ≤ c' s ∧ 0 ≤ l' s ∧ HasDerivAt a'
      ((1 - τk s) * partialFst F (k s) (l s) * a' s +
        (1 - τl s) * partialSnd F (k s) (l s) * l' s - c' s) s) →
    (∀ ε > 0, ∀ᶠ s in atTop, -ε ≤ Real.exp (-(ρ * s)) * partialFst U (c s) (l s) * a' s) →
    MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * U (c' s) (l' s)) (Set.Ici 0) →
    discountedWelfare ρ (fun s => U (c' s) (l' s)) ≤
      discountedWelfare ρ (fun s => U (c s) (l s))

-- A Ramsey plan of Chamley's economy.
private def IsChamleyRamseyPlan (ρ τbar k₀ b₀ : ℝ) (U F : ℝ → ℝ → ℝ)
    (g c l k τk τl bd : ℝ → ℝ) : Prop :=
  IsChamleyEquilibrium ρ τbar k₀ b₀ U F g c l k τk τl bd ∧
  MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * U (c s) (l s)) (Set.Ici 0) ∧
  ∀ c' l' k' τk' τl' bd' : ℝ → ℝ,
    IsChamleyEquilibrium ρ τbar k₀ b₀ U F g c' l' k' τk' τl' bd' →
    MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * U (c' s) (l' s)) (Set.Ici 0) →
    discountedWelfare ρ (fun s => U (c' s) (l' s)) ≤
      discountedWelfare ρ (fun s => U (c s) (l s))

-- A competitive equilibrium of Judd's economy from k₀.
private def IsJuddEquilibrium (ρ τbar k₀ : ℝ) (uK : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (g cK cW l k τk τl : ℝ → ℝ) : Prop :=
  k 0 = k₀ ∧ (∀ s, 0 ≤ s →
    0 ≤ cK s ∧ 0 ≤ k s ∧
    HasDerivAt k (F (k s) (l s) - cK s - cW s - g s) s ∧
    cW s = (1 - τl s) * partialSnd F (k s) (l s) * l s ∧
    HasDerivAt k ((1 - τk s) * partialFst F (k s) (l s) * k s - cK s) s ∧
    HasDerivAt (fun r => deriv uK (cK r))
      (deriv uK (cK s) * (ρ - (1 - τk s) * partialFst F (k s) (l s))) s ∧
    τk s ≤ τbar) ∧
  Tendsto (fun s => Real.exp (-(ρ * s)) * deriv uK (cK s) * k s) atTop (nhds 0) ∧
  MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * uK (cK s)) (Set.Ici 0) ∧
  ∀ cK' k' : ℝ → ℝ, k' 0 = k₀ →
    (∀ s, 0 ≤ s → 0 ≤ cK' s ∧ 0 ≤ k' s ∧
      HasDerivAt k' ((1 - τk s) * partialFst F (k s) (l s) * k' s - cK' s) s) →
    MeasureTheory.IntegrableOn (fun s => Real.exp (-(ρ * s)) * uK (cK' s)) (Set.Ici 0) →
    discountedWelfare ρ (fun s => uK (cK' s)) ≤ discountedWelfare ρ (fun s => uK (cK s))

-- A Ramsey plan of Judd's economy for welfare weights γK and γW.
private def IsJuddRamseyPlan (ρ τbar k₀ γK γW : ℝ) (uK : ℝ → ℝ) (uW F : ℝ → ℝ → ℝ)
    (g cK cW l k τk τl : ℝ → ℝ) : Prop :=
  IsJuddEquilibrium ρ τbar k₀ uK F g cK cW l k τk τl ∧
  MeasureTheory.IntegrableOn
    (fun s => Real.exp (-(ρ * s)) * (γK * uK (cK s) + γW * uW (cW s) (l s)))
    (Set.Ici 0) ∧
  ∀ cK' cW' l' k' τk' τl' : ℝ → ℝ,
    IsJuddEquilibrium ρ τbar k₀ uK F g cK' cW' l' k' τk' τl' →
    MeasureTheory.IntegrableOn
    (fun s => Real.exp (-(ρ * s)) * (γK * uK (cK' s) + γW * uW (cW' s) (l' s)))
      (Set.Ici 0) →
    discountedWelfare ρ (fun s => γK * uK (cK' s) + γW * uW (cW' s) (l' s)) ≤
      discountedWelfare ρ (fun s => γK * uK (cK s) + γW * uW (cW s) (l s))

/-- **Chamley–Judd zero long-run capital income tax theorem, as a statement to prove.** Let
$\rho > 0$, $\bar\tau > 0$ and $\bar l > 0$, and let $k_0$, $b_0$ and $\bar g$ be real. Let the
utility $U(c, l)$ be twice continuously differentiable on $(0, \infty) \times (0, \bar l)$ with
$U_c > 0$ there; let the production function $F(k, l)$ be twice continuously differentiable on
$(0, \infty)^2$ with $F_k > 0$ there and constant returns to scale, $F(r k, r l) = r F(k, l)$ for
all $k, l, r > 0$; and let government spending $g(s)$ converge to $\bar g$ as $s \to \infty$.
Discounted welfare of a flow $w$ is $\int_0^\infty e^{-\rho s} w(s)\, ds$.

(1) (Chamley.) Chamley (1986, Theorem 1; not read; unverified) states that, in a
representative-agent economy, the capital income tax rate of a Ramsey plan that converges to a
steady state converges to zero. The statement to prove here: a competitive equilibrium from
$(k_0, b_0)$ is a tuple $(c, l, k, \tau_k, \tau_l, b)$ with $k(0) = k_0$ and $b(0) = b_0$ such that,
for every $s \ge 0$: $\dot k = F(k, l) - c - g$;
$\frac{d}{ds} U_c(c, l) = U_c(c, l) (\rho - (1 - \tau_k) F_k(k, l))$;
$-U_l(c, l) = U_c(c, l) (1 - \tau_l) F_l(k, l)$;
$\frac{d}{ds}(k + b) = (1 - \tau_k) F_k (k + b) + (1 - \tau_l) F_l\, l - c$;
$\dot b = (1 - \tau_k) F_k\, b + g - \tau_k F_k\, k - \tau_l F_l\, l$; and $\tau_k \le \bar\tau$;
moreover $e^{-\rho s} U_c(c, l) (k + b) \to 0$, the discounted utility of $U(c, l)$ is integrable,
and it is at least that of every path $(c', l', a')$ with $c', l' \ge 0$, $a'(0) = k_0 + b_0$,
$\dot a' = (1 - \tau_k) F_k(k, l)\, a' + (1 - \tau_l) F_l(k, l)\, l' - c'$,
$\liminf_{s \to \infty} e^{-\rho s} U_c(c(s), l(s))\, a'(s) \ge 0$ and integrable discounted
utility. Let $(c, l, k, \tau_k, \tau_l, b)$ be a Ramsey plan: a competitive equilibrium with
integrable discounted utility at least that of every competitive equilibrium from $(k_0, b_0)$ with
integrable discounted utility. For a number $\Phi$ write
$W(c, l) = U(c, l) + \Phi (U_c(c, l)\, c + U_l(c, l)\, l)$. Suppose there are a function $\mu$ and a
number $\Phi$ such that, for all large $s$, $\dot \mu = \mu (\rho - F_k(k, l))$, $W_c(c, l) = \mu$
and $W_l(c, l) = -\mu F_l(k, l)$. Suppose also that $c \to c_\infty$, $l \to l_\infty$,
$k \to k_\infty$, $\mu \to \mu_\infty$ with $\mu_\infty \ne 0$, and $U_c(c, l) \to \lambda_\infty$
with $\lambda_\infty > 0$, where $c_\infty > 0$, $0 < l_\infty < \bar l$ and $k_\infty > 0$; that
$c$ and $l$ are differentiable at all large $s$; and that $\dot c \to 0$ and $\dot l \to 0$. Then
$\tau_k(s) \to 0$ as $s \to \infty$.

(2) (Judd.) Let $u_K$ be twice continuously differentiable on $(0, \infty)$ with $u_K' > 0$
there, let $u_W(c_W, l)$ be any function, and let $\gamma_K \ge 0$ and $\gamma_W \ge 0$ with
$\gamma_K + \gamma_W > 0$. A competitive equilibrium of the two-class economy from $k_0$ is a
tuple $(c_K, c_W, l, k, \tau_k, \tau_l)$ with $k(0) = k_0$ such that, for every $s \ge 0$:
$c_K \ge 0$ and $k \ge 0$; $\dot k = F(k, l) - c_K - c_W - g$;
$c_W = (1 - \tau_l) F_l(k, l)\, l$; $\dot k = (1 - \tau_k) F_k(k, l)\, k - c_K$;
$\frac{d}{ds} u_K'(c_K) = u_K'(c_K) (\rho - (1 - \tau_k) F_k(k, l))$; and
$\tau_k \le \bar\tau$; moreover $e^{-\rho s} u_K'(c_K)\, k \to 0$, the discounted utility of
$u_K(c_K)$ is integrable, and it is at least that of every pair $(c_K', k')$ with
$c_K', k' \ge 0$, $k'(0) = k_0$, $\dot k' = (1 - \tau_k) F_k(k, l)\, k' - c_K'$ and integrable
discounted utility. Let $(c_K, c_W, l, k, \tau_k, \tau_l)$ be a Ramsey plan for the weights
$\gamma_K, \gamma_W$: a competitive equilibrium whose discounted welfare of
$\gamma_K u_K(c_K) + \gamma_W u_W(c_W, l)$ is integrable and at least that of every competitive
equilibrium from $k_0$ with integrable welfare. Suppose there is a function $\mu$ with
$\dot \mu = \mu (\rho - F_k(k, l))$ for all large $s$; that $c_K \to c_{K,\infty}$,
$l \to l_\infty$, $k \to k_\infty$, $\mu \to \mu_\infty$ with $\mu_\infty \ne 0$, and
$u_K'(c_K) \to \lambda_{K,\infty}$ with $\lambda_{K,\infty} > 0$, where $c_{K,\infty} > 0$,
$l_\infty > 0$ and $k_\infty > 0$; that $c_K$ is differentiable at all large $s$; and that
$\dot c_K \to 0$. Then $\tau_k(s) \to 0$ as $s \to \infty$.

Sources: K. L. Judd, *Redistributive taxation in a simple perfect foresight model*, Journal
of Public Economics 28(1) (1985), 59–83, https://doi.org/10.1016/0047-2727(85)90020-9;
Theorem 2, p. 72, and Theorem 5, p. 79, for part (2). C. Chamley, *Optimal Taxation of
Capital Income in General Equilibrium with Infinite Lives*, Econometrica 54(3) (1986),
607–622, https://doi.org/10.2307/1911310; Theorem 1, for part (1) (not read;
unverified). -/
public theorem_wanted chamley_judd_zero_capital_tax
    (ρ τbar gbar lbar k₀ b₀ : ℝ) (hρ : 0 < ρ) (hτbar : 0 < τbar) (hlbar : 0 < lbar)
    (U F : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 (fun v : ℝ × ℝ => U v.1 v.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 lbar))
    (hUc : ∀ a b, 0 < a → 0 < b → b < lbar → 0 < partialFst U a b)
    (hF : ContDiffOn ℝ 2 (fun v : ℝ × ℝ => F v.1 v.2) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hFk : ∀ a b, 0 < a → 0 < b → 0 < partialFst F a b)
    (hFcrs : ∀ a b r, 0 < a → 0 < b → 0 < r → F (r * a) (r * b) = r * F a b)
    (hg : Tendsto g atTop (nhds gbar)) :
    (∀ (c l k τk τl bd μ : ℝ → ℝ) (Φ cInf lInf kInf μInf lamInf : ℝ),
      IsChamleyRamseyPlan ρ τbar k₀ b₀ U F g c l k τk τl bd →
      (∀ᶠ s in atTop, HasDerivAt μ (μ s * (ρ - partialFst F (k s) (l s))) s ∧
        partialFst (pseudoUtility U Φ) (c s) (l s) = μ s ∧
        partialSnd (pseudoUtility U Φ) (c s) (l s) = -(μ s * partialSnd F (k s) (l s))) →
      Tendsto c atTop (nhds cInf) → Tendsto l atTop (nhds lInf) →
      Tendsto k atTop (nhds kInf) → Tendsto μ atTop (nhds μInf) → μInf ≠ 0 →
      Tendsto (fun s => partialFst U (c s) (l s)) atTop (nhds lamInf) → 0 < lamInf →
      0 < cInf → 0 < lInf → lInf < lbar → 0 < kInf →
      (∀ᶠ s in atTop, DifferentiableAt ℝ c s ∧ DifferentiableAt ℝ l s) →
      Tendsto (deriv c) atTop (nhds 0) → Tendsto (deriv l) atTop (nhds 0) →
      Tendsto τk atTop (nhds 0)) ∧
    ∀ (uK : ℝ → ℝ) (uW : ℝ → ℝ → ℝ) (γK γW : ℝ) (cK cW l k τk τl μ : ℝ → ℝ)
      (cInf lInf kInf μInf lamInf : ℝ),
      ContDiffOn ℝ 2 uK (Set.Ioi 0) → (∀ a, 0 < a → 0 < deriv uK a) →
      0 ≤ γK → 0 ≤ γW → 0 < γK + γW →
      IsJuddRamseyPlan ρ τbar k₀ γK γW uK uW F g cK cW l k τk τl →
      (∀ᶠ s in atTop, HasDerivAt μ (μ s * (ρ - partialFst F (k s) (l s))) s) →
      Tendsto cK atTop (nhds cInf) → Tendsto l atTop (nhds lInf) →
      Tendsto k atTop (nhds kInf) → Tendsto μ atTop (nhds μInf) → μInf ≠ 0 →
      Tendsto (fun s => deriv uK (cK s)) atTop (nhds lamInf) → 0 < lamInf →
      0 < cInf → 0 < lInf → 0 < kInf →
      (∀ᶠ s in atTop, DifferentiableAt ℝ cK s) → Tendsto (deriv cK) atTop (nhds 0) →
      Tendsto τk atTop (nhds 0)

end WantedExt.Economics.OptimalTaxationTheoryWanted
