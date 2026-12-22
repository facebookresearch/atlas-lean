/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.DelayedLogistic
public import Domains.Biology.Epidemiology.McKendrickVonFoerster
public import MathlibExt.Analysis.PDE.SemilinearFlow.Interface
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Structured demography and resource dynamics

Formal target statements for six theorems on structured populations, delayed density
dependence, renewable resources and critical branching:

1. **Gurtin–MacCamy (1974):** the nonlinear McKendrick–von Foerster equation
   `∂ₜρ + ∂ₐρ + μ(a, P(t)) ρ = 0`, `ρ(0, t) = ∫ β(a, P(t)) ρ(a, t) da`, `P(t) = ∫ ρ(a, t) da`,
   has a unique global nonnegative solution, and its nontrivial steady states are exactly the
   profiles `(P* / ∫ Π(·, P*)) Π(a, P*)` with net reproductive number `R(P*) = 1`. The
   statements cover global well-posedness and this equilibrium characterization; the linearized
   stability principle of the same paper is not stated here.
2. **Webb (1987):** a strongly continuous semigroup has asynchronous exponential growth with a
   rank-one limit iff its essential growth bound lies below an algebraically simple, strictly
   dominant real eigenvalue of its generator.
3. **Michel–Mischler–Perthame (2005):** the general relative entropy identity, with nonnegative
   dissipation, for every convex `C¹` function `H`, illustrated on the age-structured renewal
   equation.
4. **Wright's conjecture (proved by van den Berg and Jaquette):** for `0 < α ≤ π / 2` every
   solution of `y'(t) = -α y(t - 1) (1 + y(t))` with `y(0) > -1` tends to `0`. A second
   statement gives the corresponding form for Hutchinson's delayed logistic equation: every
   solution with `r τ ≤ π / 2` and positive initial value tends to `K`. Wright's equation gets
   its own solution predicate `IsWrightEquationSolution` because it is the unit-delay form in
   `y = x / K - 1` with a free parameter `α`, whereas
   `MathlibExt.Biology.Dynamics.DelayedLogistic.IsWrightSolution` is the logarithmic form
   `y'(t) = -r (e^{y(t - τ)} - 1)`; the Hutchinson statement reuses
   `MathlibExt.Biology.Dynamics.DelayedLogistic.IsSolution`.
5. **Clark (1973, 1990):** an interior optimal sustained-yield stock satisfies the fundamental
   equation `F'(x*) - c'(x*) F(x*) / (p - c(x*)) = δ`; when the left side crosses `δ` from above
   at `x*`, the sustained-yield policy at `x*` has payoff at least that of every admissible
   policy; and with constant unit cost `c < p` and `δ > F'(0)` every optimal harvest drives the
   population extinct in finite time.
6. **Kolmogorov–Yaglom:** a critical Galton–Watson process with finite positive offspring
   variance `σ²` satisfies `n P(Z_n > 0) → 2 / σ²` and
   `P(2 Z_n / (n σ²) > x | Z_n > 0) → e^{-x}`.

The quantities these statements use (total population, survival probability, net reproductive
number, generator spectrum, essential norm and discounted harvest payoff) are `let` bindings
inside the statements, not declarations of this module; the module declares only five `Prop`
predicates and the ten wanted statements.

## References

- M. E. Gurtin and R. C. MacCamy, *Non-linear age-dependent population dynamics*, Arch. Rational
  Mech. Anal. 54 (1974), 281–300 (not read; unverified).
- M. El-doma, *Stability analysis for the Gurtin-MacCamy's age-structured population dynamics
  model*, Appl. Appl. Math. 2 (2007), 144–151, Sections 1–2, pp. 144–146.
- G. F. Webb, *Theory of Nonlinear Age-Dependent Population Dynamics*, Marcel Dekker, New York,
  1985 (not read; unverified).
- G. F. Webb, *An operator-theoretic formulation of asynchronous exponential growth*, Trans.
  Amer. Math. Soc. 303 (1987), 751–763, Definition 2.2 and Proposition 2.3, p. 753, and
  Remark 2.1, p. 754.
- P. Michel, S. Mischler and B. Perthame, *General relative entropy inequality: an illustration on
  growth models*, preprint of 3 March 2005, Theorems 2.1 and 2.2 and Example 5 of Section 2.
- P. Michel, S. Mischler and B. Perthame, *General relative entropy inequality: an illustration on
  growth models*, J. Math. Pures Appl. 84 (2005), 1235–1260 (not read; unverified).
- B. Perthame, *Transport Equations in Biology*, Frontiers in Mathematics, Birkhäuser, Basel,
  2007, Chapter 3 (not read; unverified).
- E. M. Wright, *A non-linear difference-differential equation*, J. Reine Angew. Math. 194
  (1955), 66–87 (not read; unverified).
- B. Bánhelyi, T. Csendes, T. Krisztin and A. Neumaier, *Global attractivity of the zero
  solution for Wright's equation*, SIAM J. Appl. Dyn. Syst. 13 (2014), 537–563
  (not read; unverified).
- J. B. van den Berg and J. Jaquette, *A proof of Wright's conjecture*, arXiv:1704.00029v1
  (2017), equation (1.1), p. 1, and Theorem 1.5, p. 3.
- J. B. van den Berg and J. Jaquette, *A proof of Wright's conjecture*, J. Differential
  Equations 264 (2018), 7412–7462 (not read; unverified).
- C. W. Clark, *Profit maximization and the extinction of animal species*, J. Political Economy
  81 (1973), 950–961 (not read; unverified).
- C. W. Clark, *Mathematical Bioeconomics: The Optimal Management of Renewable Resources*, 2nd
  ed., Wiley, New York, 1990, Chapters 2–4 (not read; unverified).
- A. N. Kolmogorov, *Zur Lösung einer biologischen Aufgabe*, Izv. NII Mat. Mekh. Tomsk. Univ. 2
  (1938), 1–6 (not read; unverified).
- A. M. Yaglom, *Certain limit theorems of the theory of branching random processes*, Doklady
  Akad. Nauk SSSR 56 (1947), 795–798 (not read; unverified).
- H. Kesten, P. Ney and F. Spitzer, *The Galton–Watson process with mean one and finite
  variance*, Theory Probab. Appl. 11 (1966), 513–540 (not read; unverified).
- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer-Verlag, Berlin, 1972, Chapter I,
  Section 9 (not read; unverified).
- R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, New
  York, 2016, Section 12.4, Theorem 12.7, p. 420 (authors' corrected online version of
  19 August 2026).
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.StructuredDemographyResourceDynamicsWanted

/-! ## Gurtin–MacCamy nonlinear age-structured population dynamics -/

/-- **Solution of the Gurtin–MacCamy problem.** Let $\mu(a, P)$ and $\beta(a, P)$ be the
mortality and the fertility at age $a$ when the total population is $P$, and let $\varphi$ be an
initial age density. A function $u(t, a)$ of time $t$ and age $a$ solves the Gurtin–MacCamy
problem with these data if the following hold.

1. $u(t, a) \ge 0$ for all $t, a \ge 0$.
2. For each $t \ge 0$, the age profile $a \mapsto u(t, a)$ is integrable on $(0, \infty)$.
3. The total population $P(t) = \int_0^\infty u(t, a)\,da$ is continuous on $[0, \infty)$.
4. For every horizon $T$, the function $u$ solves the McKendrick–von Foerster equation
   $\partial_t u + \partial_a u = -\mu(a, P(t))\,u$ on $[0, T] \times [0, \infty)$ along
   characteristics: it has the initial profile $\varphi$ at $t = 0$; it has the inflow
   $u(t, 0) = \int_0^\infty \beta(a, P(t))\,u(t, a)\,da$ for $0 < t \le T$; the balance term
   $-\mu(a, P(t))\,u(t, a)$ is integrable along each characteristic line $t - a = \text{const}$;
   and along each characteristic, $u$ equals its starting value (given by the initial profile or
   by the inflow) plus the integral of the balance term.

The birth law is not imposed at $t = 0$.

Source: Defined here. The Gurtin–MacCamy problem is problem (1) of M. El-doma, *Stability
analysis for the Gurtin-MacCamy's age-structured population dynamics model*, Appl. Appl. Math. 2
(2007), 144–151, Section 1, pp. 144–145, which takes it from M. E. Gurtin and R. C. MacCamy,
*Non-linear age-dependent population dynamics*, Arch. Rational Mech. Anal. 54 (1974), 281–300
(not read; unverified); the solution notion along characteristics and the convention at $t = 0$
are chosen here. -/
structure IsGurtinMacCamySolution (μ β : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    Prop where
  nonneg : ∀ t a, 0 ≤ t → 0 ≤ a → 0 ≤ u t a
  integrableOn : ∀ t, 0 ≤ t → IntegrableOn (u t) (Set.Ioi 0)
  continuousOn_totalPopulation : ContinuousOn (fun t => ∫ a in Set.Ioi 0, u t a) (Set.Ici 0)
  isSolution : ∀ T,
    let totalPopulation : ℝ → ℝ := fun t => ∫ a in Set.Ioi 0, u t a
    Domains.Biology.Epidemiology.McKendrickVonFoerster.IsSolution T
      (fun t a => -(μ a (totalPopulation t) * u t a)) φ
      (fun t => ∫ a in Set.Ioi 0, β a (totalPopulation t) * u t a) u

/-- **Gurtin–MacCamy global existence and uniqueness, as a statement to prove.** Let the
mortality $\mu(a, P)$ and the fertility $\beta(a, P)$ be continuous and nonnegative for
$a, P \ge 0$, let $\beta(a, P) \le C$ there for some constant $C$, and let both be locally
Lipschitz in $P$ uniformly in $a$: for every $R$ there is $L$ with
$|\mu(a, P) - \mu(a, Q)| \le L\,|P - Q|$ and $|\beta(a, P) - \beta(a, Q)| \le L\,|P - Q|$ for all
$a \ge 0$ and $P, Q \in [0, R]$. Let the initial age density $\varphi$ be nonnegative on
$[0, \infty)$ and integrable on $(0, \infty)$. Then the Gurtin–MacCamy problem with these data has
a solution, and any two solutions $u_1$ and $u_2$ satisfy $u_1(t, a) = u_2(t, a)$ for all
$t, a \ge 0$.

Here a solution is a function $u(t, a)$, nonnegative for $t, a \ge 0$, whose age profiles
$a \mapsto u(t, a)$ are integrable on $(0, \infty)$ for $t \ge 0$ and whose total population
$P(t) = \int_0^\infty u(t, a)\,da$ is continuous on $[0, \infty)$, such that for every horizon
$T$ it solves $\partial_t u + \partial_a u = -\mu(a, P(t))\,u$ on $[0, T] \times [0, \infty)$
along characteristics, with initial profile $\varphi$ at $t = 0$ and inflow
$u(t, 0) = \int_0^\infty \beta(a, P(t))\,u(t, a)\,da$ for $0 < t \le T$: the balance term
$-\mu(a, P(t))\,u(t, a)$ is integrable along each characteristic, and along each characteristic
$u$ equals its starting value (from the initial profile or the inflow) plus the integral of the
balance term. The birth law is not imposed at $t = 0$.

Source: G. F. Webb, *Theory of Nonlinear Age-Dependent Population Dynamics*, Marcel Dekker, New
York, 1985, Chapter 2 (not read; unverified). Existence and uniqueness for this problem go back to
Gurtin and MacCamy (1974), as reported by M. El-doma, *Stability analysis for the Gurtin-MacCamy's
age-structured population dynamics model*, Appl. Appl. Math. 2 (2007), 144–151, Section 1,
p. 145. The hypotheses on $\mu$, $\beta$ and $\varphi$ and the solution notion are chosen here and
have not been compared with those of either work. -/
theorem_wanted gurtinMacCamy_existsUnique (μ β : ℝ → ℝ → ℝ) (φ : ℝ → ℝ)
    (hμc : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hβc : ContinuousOn (Function.uncurry β) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hμ0 : ∀ a P, 0 ≤ a → 0 ≤ P → 0 ≤ μ a P)
    (hβ0 : ∀ a P, 0 ≤ a → 0 ≤ P → 0 ≤ β a P)
    (hβb : ∃ C, ∀ a P, 0 ≤ a → 0 ≤ P → β a P ≤ C)
    (hlip : ∀ R, ∃ L, ∀ a P Q, 0 ≤ a → P ∈ Set.Icc 0 R → Q ∈ Set.Icc 0 R →
      |μ a P - μ a Q| ≤ L * |P - Q| ∧ |β a P - β a Q| ≤ L * |P - Q|)
    (hφ0 : ∀ a, 0 ≤ a → 0 ≤ φ a) (hφi : IntegrableOn φ (Set.Ioi 0)) :
    (∃ u, IsGurtinMacCamySolution μ β φ u) ∧
    ∀ u₁ u₂, IsGurtinMacCamySolution μ β φ u₁ → IsGurtinMacCamySolution μ β φ u₂ →
      ∀ t a, 0 ≤ t → 0 ≤ a → u₁ t a = u₂ t a

/-- **Steady states of the Gurtin–MacCamy problem, as a statement to prove.** Let the mortality
$\mu(a, P)$ be continuous for $a, P \ge 0$, let $\beta(a, P)$ be the fertility, and let
$P^* > 0$. Write $\Pi(a) = \exp\bigl(-\int_0^a \mu(\alpha, P^*)\,d\alpha\bigr)$ for the
probability of survival to age $a$ when the total population is held at $P^*$, and
$R(P^*) = \int_0^\infty \beta(a, P^*)\,\Pi(a)\,da$ for the net reproductive number at $P^*$. A
time-independent age density $u(t, a) = \psi(a)$ is a solution of the Gurtin–MacCamy problem
with initial density $\psi$ and has total population $\int_0^\infty \psi(a)\,da = P^*$ if and only
if $R(P^*) = 1$, $\Pi$ is integrable on $(0, \infty)$, and
$\psi(a) = \frac{P^*}{\int_0^\infty \Pi(\alpha)\,d\alpha}\,\Pi(a)$ for every $a \ge 0$.

Here a solution with initial density $\psi$ is a function $u(t, a)$, nonnegative for
$t, a \ge 0$, whose age profiles $a \mapsto u(t, a)$ are integrable on $(0, \infty)$ for
$t \ge 0$ and whose total population $P(t) = \int_0^\infty u(t, a)\,da$ is continuous on
$[0, \infty)$, such that for every horizon $T$ it solves
$\partial_t u + \partial_a u = -\mu(a, P(t))\,u$ on $[0, T] \times [0, \infty)$ along
characteristics, with initial profile $\psi$ at $t = 0$ and inflow
$u(t, 0) = \int_0^\infty \beta(a, P(t))\,u(t, a)\,da$ for $0 < t \le T$: the balance term
$-\mu(a, P(t))\,u(t, a)$ is integrable along each characteristic, and along each characteristic
$u$ equals its starting value (from the initial profile or the inflow) plus the integral of the
balance term. The birth law is not imposed at $t = 0$.

Source: M. El-doma, *Stability analysis for the Gurtin-MacCamy's age-structured population
dynamics model*, Appl. Appl. Math. 2 (2007), 144–151, Section 2, equations (3)–(7) and
Theorem 2.1, pp. 145–146, for steady states that solve $\psi'(a) = -\mu(a, P^*)\,\psi(a)$ and
$\psi(0) = \int_0^\infty \beta(a, P^*)\,\psi(a)\,da$. The solution notion along characteristics
and the integrability condition on $\Pi$ are chosen here and have not been compared with that
source. -/
theorem_wanted gurtinMacCamy_equilibrium_iff (μ β : ℝ → ℝ → ℝ)
    (hμc : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Ici 0))
    (Pstar : ℝ) (hP : 0 < Pstar) (ψ : ℝ → ℝ) :
    let survivalProb : ℝ → ℝ := fun a => Real.exp (-∫ α in (0 : ℝ)..a, μ α Pstar)
    let netReproductiveNumber : ℝ := ∫ a in Set.Ioi 0, β a Pstar * survivalProb a
    let totalPopulation : ℝ := ∫ a in Set.Ioi 0, ψ a
    (IsGurtinMacCamySolution μ β ψ (fun _ a => ψ a) ∧ totalPopulation = Pstar) ↔
      netReproductiveNumber = 1 ∧ IntegrableOn survivalProb (Set.Ioi 0) ∧
        ∀ a, 0 ≤ a → ψ a = Pstar / (∫ α in Set.Ioi 0, survivalProb α) * survivalProb a

/-! ## Webb's asynchronous exponential growth -/

section Webb

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Asynchronous exponential growth with a rank-one limit.** A family $(T(t))_{t \ge 0}$ of
bounded complex-linear operators on a complex Banach space $X$ has asynchronous exponential
growth with intrinsic growth constant $\lambda_0 \in \mathbb{R}$ if there is a bounded operator
$P_0$ on $X$ whose range is one-dimensional such that $e^{-\lambda_0 t}\,T(t) \to P_0$ in the
operator norm as $t \to \infty$.

Source: Defined here. Asynchronous exponential growth is defined in G. F. Webb, *An
operator-theoretic formulation of asynchronous exponential growth*, Trans. Amer. Math. Soc. 303
(1987), 751–763, Definition 2.2, p. 753, with a nonzero finite-rank limit; the rank-one form is
chosen here. -/
def HasAsyncExpGrowth (T : ℝ≥0 → X →L[ℂ] X) (lam₀ : ℝ) : Prop :=
  ∃ P₀ : X →L[ℂ] X, Module.finrank ℂ (LinearMap.range P₀.toLinearMap) = 1 ∧
    Tendsto (fun t : ℝ≥0 => ((Real.exp (-(lam₀ * t)) : ℝ) : ℂ) • T t) atTop (𝓝 P₀)

/-- **Webb's asynchronous exponential growth theorem, as a statement to prove.** Let $X$ be a
complex Banach space and let $(T(t))_{t \ge 0}$ be bounded complex-linear operators on $X$ that
form a strongly continuous semigroup: $T(0) = I$, $T(s + t) = T(s)\,T(t)$ for $s, t \ge 0$, every
orbit $t \mapsto T(t)x$ is continuous, and $\|T(t)\|$ is bounded on every interval $[0, t_1]$.
Let $A$ be its generator: its domain $D(A)$ is the set of $x \in X$ for which $(T(t)x - x)/t$
converges as $t \to 0^+$, and $Ax$ is that limit. Let $\sigma(A)$ be the spectrum of $A$, the set
of $z \in \mathbb{C}$ for which $z - A : D(A) \to X$ is not a bijection, and let
$\|S\|_{\mathrm{ess}} = \inf\{\|S - K\| : K \text{ compact}\}$ be the essential norm of a bounded
operator $S$ on $X$, its distance to the compact operators. Let $\lambda_0 \in \mathbb{R}$. Then
there is a bounded operator $P_0$ on $X$ with one-dimensional range such that
$e^{-\lambda_0 t}\,T(t) \to P_0$ as $t \to \infty$ if and only if:

1. (essential growth bound below $\lambda_0$) there are $\omega < \lambda_0$ and $M$ with
   $\|T(t)\|_{\mathrm{ess}} \le M e^{\omega t}$ for every $t \ge 0$;
2. (simple eigenvalue) the eigenspace $\{x \in D(A) : Ax = \lambda_0 x\}$ is the line spanned by
   some $v \ne 0$;
3. (no generalized eigenvectors) every $x \in D(A)$ with $\lambda_0 x - Ax \in D(A)$ and
   $A(\lambda_0 x - Ax) = \lambda_0 (\lambda_0 x - Ax)$ satisfies $Ax = \lambda_0 x$;
4. (strict dominance) every $z \ne \lambda_0$ in $\sigma(A)$ has $\operatorname{Re} z < \lambda_0$.

Convergence is taken in the operator norm.

Source: G. F. Webb, *An operator-theoretic formulation of asynchronous exponential growth*,
Trans. Amer. Math. Soc. 303 (1987), 751–763, Proposition 2.3, p. 753, with the rank-one case in
Remark 2.1(iv), p. 754. There the limit in Definition 2.2, p. 753, is a nonzero finite-rank
operator, the essential growth bound is defined through the measure of noncompactness, and the
spectral conditions are that $\lambda_0$ is the only point of $\sigma(A)$ with real part
$\sup \operatorname{Re} \sigma(A)$ and is a simple pole of the resolvent of $A$. The rank-one form
and the four conditions as written are chosen here. -/
theorem_wanted webb_hasAsyncExpGrowth_iff (T : ℝ≥0 → X →L[ℂ] X)
    (hT : MathlibExt.Analysis.PDE.SemilinearFlow.IsC0Semigroup
      (fun t => (T t).restrictScalars ℝ))
    (lam₀ : ℝ) :
    let A := MathlibExt.Analysis.PDE.SemilinearFlow.HasGeneratorAt
      (fun t => (T t).restrictScalars ℝ)
    let essNorm : (X →L[ℂ] X) → ℝ := fun S =>
      ⨅ K : {K : X →L[ℂ] X // IsCompactOperator (K : X → X)}, ‖S - K.1‖
    let generatorSpectrum : Set ℂ :=
      {z | ¬ ∀ y : X, ∃! x : X, ∃ w : X, A x w ∧ z • x - w = y}
    HasAsyncExpGrowth T lam₀ ↔
      (∃ ω < lam₀, ∃ M : ℝ, ∀ t : ℝ≥0, essNorm (T t) ≤ M * Real.exp (ω * t)) ∧
      (∃ v : X, v ≠ 0 ∧ ∀ x, A x ((lam₀ : ℂ) • x) ↔ ∃ a : ℂ, x = a • v) ∧
      (∀ x w, A x w → A ((lam₀ : ℂ) • x - w) ((lam₀ : ℂ) • ((lam₀ : ℂ) • x - w)) →
          w = (lam₀ : ℂ) • x) ∧
      (∀ z ∈ generatorSpectrum, z ≠ (lam₀ : ℂ) → z.re < lam₀)

end Webb

/-! ## The general relative entropy principle -/

/-- **Classical solution of the renewal equation.** Let $d$ be a death rate and $B$ a birth rate,
both functions of age $x$. A function $n(t, x)$ of time $t$ and age $x$ is a classical solution of
the renewal (McKendrick) equation with these rates if $(t, x) \mapsto n(t, x)$ is continuously
differentiable on $\mathbb{R}^2$; $\partial_t n(t, x) + \partial_x n(t, x) + d(x)\,n(t, x) = 0$
for $t, x > 0$; $n(t, 0) = \int_0^\infty B(x)\,n(t, x)\,dx$ for $t \ge 0$; and there is $R$ with
$n(t, x) = 0$ whenever $t \ge 0$ and $x \ge t + R$.

Source: Defined here. The renewal equation, with time-periodic rates, is equation (2.19) of
Example 5 in Section 2 of P. Michel, S. Mischler and B. Perthame, *General relative entropy
inequality: an illustration on growth models*, preprint of 3 March 2005; the journal version is
J. Math. Pures Appl. 84 (2005), 1235–1260 (not read; unverified). The classical solution class is
chosen here. -/
structure IsClassicalRenewalSolution (d B : ℝ → ℝ) (n : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 (Function.uncurry n)
  transport : ∀ t x, 0 < t → 0 < x → ∃ nt nx : ℝ,
    HasDerivAt (fun s => n s x) nt t ∧ HasDerivAt (n t) nx x ∧ nt + nx + d x * n t x = 0
  birth : ∀ t, 0 ≤ t → n t 0 = ∫ x in Set.Ioi 0, B x * n t x
  compactSupport : ∃ R, ∀ t x, 0 ≤ t → t + R ≤ x → n t x = 0

/-- **General relative entropy for the renewal equation, as a statement to prove.** Let $d$ and
$B$ be real functions of age $x$ with $B \ge 0$ on $[0, \infty)$, and let $\lambda \in \mathbb{R}$,
$N$ and $\phi$ be principal eigenelements: $N > 0$ on $[0, \infty)$ with
$N'(x) = -(\lambda + d(x))\,N(x)$ for $x \ge 0$ and $N(0) = \int_0^\infty B(x)\,N(x)\,dx$;
$\phi > 0$ on $[0, \infty)$ with $\phi'(x) = (\lambda + d(x))\,\phi(x) - \phi(0)\,B(x)$ for
$x \ge 0$; and $\phi N$ integrable on $(0, \infty)$. The derivatives of $N$ and $\phi$ are taken
within $[0, \infty)$, so they are one-sided at $x = 0$. Let $n$ be a classical solution of the
renewal equation with death rate $d$ and birth rate $B$: $n$ is continuously differentiable on
$\mathbb{R}^2$, satisfies $\partial_t n + \partial_x n + d(x)\,n = 0$ for $t, x > 0$ and
$n(t, 0) = \int_0^\infty B(x)\,n(t, x)\,dx$ for $t \ge 0$, and for some $R$ vanishes whenever
$t \ge 0$ and $x \ge t + R$. Write $\tilde n(t, x) = e^{-\lambda t}\,n(t, x)$. Then:

1. (conservation) $\int_0^\infty \phi(x)\,\tilde n(t, x)\,dx = \int_0^\infty \phi(x)\,n(0, x)\,dx$
   for every $t \ge 0$;
2. (entropy identity) for every convex continuously differentiable $H : \mathbb{R} \to \mathbb{R}$
   and every $t > 0$, writing $u(x) = \tilde n(t, x) / N(x)$,
   $I_1 = \int_0^\infty B(x)\,N(x)\,H(u(x))\,dx$, $I_2 = \int_0^\infty B(x)\,N(x)\,u(x)\,dx$ and
   $D_H(t) = \phi(0)\,\bigl(I_1 - N(0)\,H(I_2 / N(0))\bigr)$, the function
   $s \mapsto \int_0^\infty \phi(x)\,N(x)\,H(\tilde n(s, x) / N(x))\,dx$ has derivative
   $-D_H(t)$ at $s = t$, and $D_H(t) \ge 0$.

Source: P. Michel, S. Mischler and B. Perthame, *General relative entropy inequality: an
illustration on growth models*, preprint of 3 March 2005, Theorem 2.1 with (2.9)–(2.10) and the
conservation law (2.21) of Theorem 2.2, applied to the renewal equation (2.19) through the
choice (2.20) of Example 5; the journal version is J. Math. Pures Appl. 84 (2005), 1235–1260
(not read; unverified). B. Perthame, *Transport Equations in Biology*, Frontiers in Mathematics,
Birkhäuser, Basel, 2007, Chapter 3 (not read; unverified). The hypotheses on the eigenelements
and the classical solution class are chosen here and have not been compared with these
sources. -/
theorem_wanted renewal_general_relative_entropy (d B N φ : ℝ → ℝ) (lam : ℝ)
    (hB : ∀ x, 0 ≤ x → 0 ≤ B x)
    (hNpos : ∀ x, 0 ≤ x → 0 < N x)
    (hN : ∀ x, 0 ≤ x → HasDerivWithinAt N (-(lam + d x) * N x) (Set.Ici 0) x)
    (hN0 : N 0 = ∫ x in Set.Ioi 0, B x * N x)
    (hφpos : ∀ x, 0 ≤ x → 0 < φ x)
    (hφ : ∀ x, 0 ≤ x →
      HasDerivWithinAt φ ((lam + d x) * φ x - φ 0 * B x) (Set.Ici 0) x)
    (hφN : IntegrableOn (fun x => φ x * N x) (Set.Ioi 0))
    (n : ℝ → ℝ → ℝ) (hn : IsClassicalRenewalSolution d B n) :
    (∀ t, 0 ≤ t → ∫ x in Set.Ioi 0, φ x * (Real.exp (-(lam * t)) * n t x) =
      ∫ x in Set.Ioi 0, φ x * n 0 x) ∧
    ∀ H : ℝ → ℝ, ContDiff ℝ 1 H → ConvexOn ℝ Set.univ H → ∀ t, 0 < t →
      let u : ℝ → ℝ := fun x => Real.exp (-(lam * t)) * n t x / N x
      let D : ℝ := φ 0 * ((∫ x in Set.Ioi 0, B x * N x * H (u x)) -
        N 0 * H ((∫ x in Set.Ioi 0, B x * N x * u x) / N 0))
      HasDerivAt (fun s => ∫ x in Set.Ioi 0,
          φ x * N x * H (Real.exp (-(lam * s)) * n s x / N x)) (-D) t ∧
        0 ≤ D

/-! ## Wright's conjecture -/

/-- **Solution of Wright's equation.** For a real parameter $\alpha$, a function $y$ solves
Wright's equation $y'(t) = -\alpha\,y(t - 1)\,(1 + y(t))$ for $t \ge 0$ if $y$ is continuous on
$[-1, \infty)$ and, at every $t \ge 0$, $y$ has right derivative
$-\alpha\,y(t - 1)\,(1 + y(t))$. The values of $y$ on $[-1, 0]$ are its history.

Source: Defined here. Wright's equation is equation (1.1), p. 1, of J. B. van den Berg and
J. Jaquette, *A proof of Wright's conjecture*, arXiv:1704.00029v1 (2017), which refers on p. 2 to
E. M. Wright, *A non-linear difference-differential equation*, J. Reine Angew. Math. 194 (1955),
66–87 (not read; unverified); the solution notion with right derivatives is chosen here. -/
structure IsWrightEquationSolution (α : ℝ) (y : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn y (Set.Ici (-1))
  hasDerivWithinAt : ∀ t, 0 ≤ t →
    HasDerivWithinAt y (-α * y (t - 1) * (1 + y t)) (Set.Ici t) t

/-- **Wright's conjecture, as a statement to prove.** Let $0 < \alpha \le \pi / 2$. Let $y$ solve
Wright's equation $y'(t) = -\alpha\,y(t - 1)\,(1 + y(t))$ for $t \ge 0$, in the sense that $y$ is
continuous on $[-1, \infty)$ and has this right derivative at every $t \ge 0$, and suppose
$y(0) > -1$. Then $y(t) \to 0$ as $t \to \infty$.

Source: J. B. van den Berg and J. Jaquette, *A proof of Wright's conjecture*, arXiv:1704.00029v1
(2017), Theorem 1.5, p. 3. The case $\alpha \le 3/2$ is due to E. M. Wright, *A non-linear
difference-differential equation*, J. Reine Angew. Math. 194 (1955), 66–87, and the range
$[1.5, \pi/2 - 1.9633 \cdot 10^{-4}]$ to B. Bánhelyi, T. Csendes, T. Krisztin and A. Neumaier,
*Global attractivity of the zero solution for Wright's equation*, SIAM J. Appl. Dyn. Syst. 13
(2014), 537–563, both as stated by van den Berg and Jaquette, arXiv:1704.00029v1, pp. 2–3. The
journal version is J. B. van den Berg and J. Jaquette, *A proof of Wright's conjecture*,
J. Differential Equations 264 (2018), 7412–7462 (not read; unverified). -/
theorem_wanted wright_conjecture (α : ℝ) (hα : 0 < α) (hαπ : α ≤ Real.pi / 2) (y : ℝ → ℝ)
    (hy : IsWrightEquationSolution α y) (hy0 : -1 < y 0) :
    Tendsto y atTop (𝓝 0)

/-- **Global attractivity for Hutchinson's delayed logistic equation, as a statement to prove.**
Let $r > 0$, $K > 0$ and $\tau \ge 0$ with $r \tau \le \pi / 2$. Let $x$ solve
Hutchinson's delayed logistic equation $x'(t) = r\,x(t)\,\bigl(1 - x(t - \tau) / K\bigr)$ for
$t \ge 0$ with initial history $\varphi$ on $[-\tau, 0]$, that is, $x = \varphi$ on $[-\tau, 0]$,
$x$ is continuous on $[-\tau, \infty)$, and at every $t \ge 0$ the right derivative of $x$ is
$r\,x(t)\,\bigl(1 - x(t - \tau)/K\bigr)$, and suppose $\varphi(0) > 0$. Then $x(t) \to K$ as
$t \to \infty$.

Source: J. B. van den Berg and J. Jaquette, *A proof of Wright's conjecture*, arXiv:1704.00029v1
(2017), Theorem 1.5, p. 3, for Wright's equation. The source states the result for Wright's
equation, not in this delayed-logistic form (nor the $\tau = 0$ case); the rescaling to
Hutchinson's delayed logistic equation is stated here. -/
theorem_wanted hutchinson_tendsto_carryingCapacity (r K τ : ℝ) (hr : 0 < r) (hK : 0 < K)
    (hτ : 0 ≤ τ) (hrτ : r * τ ≤ Real.pi / 2) (φ x : ℝ → ℝ)
    (hx : MathlibExt.Biology.Dynamics.DelayedLogistic.IsSolution r K τ φ x) (hφ : 0 < φ 0) :
    Tendsto x atTop (𝓝 K)

/-! ## Clark's renewable-resource economics -/

/-- **Admissible harvest policy.** Let $F$ be the net growth function of a stock, $h_{\max}$ the
harvest capacity and $x_0$ the initial stock. A harvest rate $h$ and a stock path $x$ form an
admissible pair for the stock dynamics $x' = F(x) - h$ if $h$ is measurable with
$0 \le h(t) \le h_{\max}$ for $t \ge 0$, $x$ is continuous and nonnegative on $[0, \infty)$, and
$x(t) = x_0 + \int_0^t \bigl(F(x(s)) - h(s)\bigr)\,ds$ for $t \ge 0$.

Source: Defined here. The harvesting model is that of C. W. Clark, *Mathematical Bioeconomics:
The Optimal Management of Renewable Resources*, 2nd ed., Wiley, New York, 1990, Chapter 2
(not read; unverified); the admissible class is chosen here. -/
structure IsAdmissibleHarvest (F : ℝ → ℝ) (hmax x₀ : ℝ) (h x : ℝ → ℝ) : Prop where
  measurable_harvest : Measurable h
  harvest_mem : ∀ t, 0 ≤ t → h t ∈ Set.Icc 0 hmax
  continuousOn_stock : ContinuousOn x (Set.Ici 0)
  stock_nonneg : ∀ t, 0 ≤ t → 0 ≤ x t
  stock_eq : ∀ t, 0 ≤ t → x t = x₀ + ∫ s in (0 : ℝ)..t, (F (x s) - h s)

/-- **Clark's fundamental equation (necessity), as a statement to prove.** Clark's fundamental
equation (necessity), as C. W. Clark states it in *Mathematical Bioeconomics*, 2nd ed., Wiley,
1990, Chapter 2 (not read; unverified), in the form to prove here: let the net growth $F$ be
concave on $[0, \infty)$ with $F(0) = F(K) = 0$, let the unit harvest cost $c$ be continuous
on $[0, K]$, let $p$ be the price, $\delta > 0$ the discount rate and $h_{\max}$ the harvest
capacity. The payoff of a harvest rate $h$ along a stock path $x$ is the discounted net revenue
$J(h, x) = \int_0^\infty e^{-\delta t}\,\bigl(p - c(x(t))\bigr)\,h(t)\,dt$. A pair $(h, x)$ is
admissible from an initial stock $x_0$ if $h$ is measurable with
$0 \le h(t) \le h_{\max}$ for $t \ge 0$, $x$ is continuous and nonnegative on $[0, \infty)$, and
$x(t) = x_0 + \int_0^t \bigl(F(x(s)) - h(s)\bigr)\,ds$ for $t \ge 0$. Let $x^* \in (0, K)$ with
$p > c(x^*)$ and $F(x^*) < h_{\max}$, and let $F$ and $c$ be differentiable at $x^*$ with
derivatives $F'(x^*)$ and $c'(x^*)$. If every admissible pair from $x_0 = x^*$ has payoff at most
that of the sustained-yield policy, the constant harvest $h \equiv F(x^*)$ with the constant stock
$x \equiv x^*$, then $F'(x^*) - \frac{c'(x^*)\,F(x^*)}{p - c(x^*)} = \delta$.

Source: C. W. Clark, *Mathematical Bioeconomics: The Optimal Management of Renewable Resources*,
2nd ed., Wiley, New York, 1990, Chapter 2 (not read; unverified). The hypotheses and the
admissible class are chosen here and have not been compared with this source. -/
theorem_wanted clark_fundamental_equation (F c : ℝ → ℝ) (K p δ hmax xs dF dc : ℝ)
    (hFconc : ConcaveOn ℝ (Set.Ici 0) F) (hF0 : F 0 = 0) (hFK : F K = 0)
    (hc : ContinuousOn c (Set.Icc 0 K)) (hδ : 0 < δ) (hxs : xs ∈ Set.Ioo 0 K)
    (hp : c xs < p) (hhmax : F xs < hmax)
    (hdF : HasDerivAt F dF xs) (hdc : HasDerivAt c dc xs) :
    let harvestPayoff : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun h x =>
      ∫ t in Set.Ioi 0, Real.exp (-(δ * t)) * ((p - c (x t)) * h t)
    (∀ h x, IsAdmissibleHarvest F hmax xs h x →
        harvestPayoff h x ≤ harvestPayoff (fun _ => F xs) (fun _ => xs)) →
      dF - dc * F xs / (p - c xs) = δ

/-- **Clark's fundamental equation (sufficiency), as a statement to prove.** Clark's fundamental
equation (sufficiency), as C. W. Clark states it in *Mathematical Bioeconomics*, 2nd ed., Wiley,
1990, Chapter 2 (not read; unverified), in the form to prove here: let the net growth $F$ be
concave on $[0, \infty)$ with $F(0) = F(K) = 0$, let the unit harvest cost $c$ be
continuous on $[0, K]$ with $c(x) < p$ there, where $p$ is the price, let
$\delta > 0$ be the discount rate, and let $F$ and $c$ be differentiable at every
$x \in (0, K)$ with derivatives $F'(x)$ and $c'(x)$. The payoff of a harvest rate $h$ along a
stock path $x$ is $J(h, x) = \int_0^\infty e^{-\delta t}\,\bigl(p - c(x(t))\bigr)\,h(t)\,dt$. For a
harvest capacity $h_{\max}$, a pair $(h, x)$ is admissible from an initial stock $x_0$ if $h$ is
measurable with $0 \le h(t) \le h_{\max}$ for $t \ge 0$, $x$ is continuous and nonnegative on
$[0, \infty)$, and $x(t) = x_0 + \int_0^t \bigl(F(x(s)) - h(s)\bigr)\,ds$ for $t \ge 0$. Let
$x^* \in (0, K)$ be such that $F'(x) - c'(x)\,F(x) / (p - c(x))$ exceeds $\delta$ for
$x \in (0, x^*)$ and is below $\delta$ for $x \in (x^*, K)$. Then, for every harvest capacity
$h_{\max}$, every admissible pair from $x_0 = x^*$ has payoff at most the payoff of the
sustained-yield policy, the constant harvest $h \equiv F(x^*)$ with the constant stock
$x \equiv x^*$. The comparison is of payoffs only: the sustained-yield policy itself need not be
admissible for the given capacity.

Source: C. W. Clark, *Mathematical Bioeconomics: The Optimal Management of Renewable Resources*,
2nd ed., Wiley, New York, 1990, Chapter 2 (not read; unverified). The hypotheses and the
admissible class are chosen here and have not been compared with the source. -/
theorem_wanted clark_stationary_optimal_of_fundamental_equation (F c dF dc : ℝ → ℝ)
    (K p δ hmax xs : ℝ)
    (hFconc : ConcaveOn ℝ (Set.Ici 0) F) (hF0 : F 0 = 0) (hFK : F K = 0)
    (hc : ContinuousOn c (Set.Icc 0 K)) (hp : ∀ x ∈ Set.Icc 0 K, c x < p) (hδ : 0 < δ)
    (hxs : xs ∈ Set.Ioo 0 K)
    (hdF : ∀ x ∈ Set.Ioo 0 K, HasDerivAt F (dF x) x)
    (hdc : ∀ x ∈ Set.Ioo 0 K, HasDerivAt c (dc x) x)
    (hbelow : ∀ x ∈ Set.Ioo 0 xs, δ < dF x - dc x * F x / (p - c x))
    (habove : ∀ x ∈ Set.Ioo xs K, dF x - dc x * F x / (p - c x) < δ) :
    let harvestPayoff : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun h x =>
      ∫ t in Set.Ioi 0, Real.exp (-(δ * t)) * ((p - c (x t)) * h t)
    ∀ h x, IsAdmissibleHarvest F hmax xs h x →
      harvestPayoff h x ≤ harvestPayoff (fun _ => F xs) (fun _ => xs)

/-- **Clark's bioeconomic extinction theorem, as a statement to prove.** Clark's extinction
result, as C. W. Clark states it in *Mathematical Bioeconomics*, 2nd ed., Wiley, 1990, Chapter 2
(not read; unverified), in the form to prove here: let the net growth $F$ be concave on
$[0, \infty)$ with $F(0) = F(K) = 0$ and right derivative $r$ at $0$, let the unit
harvest cost be a constant $c_0$ below the price $p$, let the discount rate satisfy $\delta > r$,
let the harvest capacity $h_{\max}$ exceed $F(x)$ for every $x \in [0, K]$, and let
$x_0 \in [0, K]$. The payoff of a harvest rate $h$ is the discounted net revenue
$J(h) = \int_0^\infty e^{-\delta t}\,(p - c_0)\,h(t)\,dt$. A pair $(h, x)$ of a harvest rate and
a stock path is admissible from $x_0$ if $h$ is measurable with $0 \le h(t) \le h_{\max}$ for
$t \ge 0$, $x$ is continuous and nonnegative on $[0, \infty)$, and
$x(t) = x_0 + \int_0^t \bigl(F(x(s)) - h(s)\bigr)\,ds$ for $t \ge 0$. Then:

1. some admissible pair from $x_0$ has the largest payoff among all admissible pairs from $x_0$;
2. every admissible pair from $x_0$ with the largest payoff drives the stock extinct in finite
   time: there is $T \ge 0$ with $x(t) = 0$ for every $t \ge T$.

Source: C. W. Clark, *Mathematical Bioeconomics: The Optimal Management of Renewable Resources*,
2nd ed., Wiley, New York, 1990, Chapter 2 (not read; unverified). The hypotheses and the
admissible class are chosen here and have not been compared with this source. -/
theorem_wanted clark_bioeconomic_extinction (F : ℝ → ℝ) (K r p c₀ δ hmax x₀ : ℝ)
    (hFconc : ConcaveOn ℝ (Set.Ici 0) F) (hF0 : F 0 = 0) (hFK : F K = 0)
    (hr : HasDerivWithinAt F r (Set.Ici 0) 0) (hc : c₀ < p) (hδ : r < δ)
    (hhmax : ∀ x ∈ Set.Icc 0 K, F x < hmax) (hx₀ : x₀ ∈ Set.Icc 0 K) :
    let c : ℝ → ℝ := fun _ => c₀
    let harvestPayoff : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun h x =>
      ∫ t in Set.Ioi 0, Real.exp (-(δ * t)) * ((p - c (x t)) * h t)
    (∃ h x, IsAdmissibleHarvest F hmax x₀ h x ∧ ∀ h' x', IsAdmissibleHarvest F hmax x₀ h' x' →
        harvestPayoff h' x' ≤ harvestPayoff h x) ∧
    ∀ h x, IsAdmissibleHarvest F hmax x₀ h x →
      (∀ h' x', IsAdmissibleHarvest F hmax x₀ h' x' →
        harvestPayoff h' x' ≤ harvestPayoff h x) →
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → x t = 0

/-! ## Kolmogorov's survival asymptotic and Yaglom's exponential limit law -/

/-- **Kolmogorov–Yaglom theorem for critical Galton–Watson processes, as a statement to prove.**
Let $\nu$ be a probability distribution on $\{0, 1, 2, \dots\}$, the offspring law, with mean
$\sum_k k\,\nu\{k\} = 1$ and finite positive variance $\sigma^2 = \sum_k (k - 1)^2\,\nu\{k\}$.
Let $Z_n$ be the size of generation $n$ of the Galton–Watson process with offspring law $\nu$
started from one individual: $Z_0 = 1$, and given $Z_n = z$, the next generation $Z_{n+1}$ is
distributed as the sum of $z$ independent random variables with law $\nu$. Then:

1. (Kolmogorov) $n\,P(Z_n > 0) \to 2 / \sigma^2$ as $n \to \infty$;
2. (Yaglom) for every $x \ge 0$,
   $P\bigl(2 Z_n / (n \sigma^2) > x \bigm| Z_n > 0\bigr) \to e^{-x}$ as $n \to \infty$.

Source: R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press,
New York, 2016, Section 12.4, Theorem 12.7, p. 420, read in the authors' corrected online version
of 19 August 2026, where part 2 is the convergence of the law of $Z_n / n$ given $Z_n > 0$ to the
exponential law with mean $\sigma^2 / 2$. There the theorem is credited to Kesten, Ney and
Spitzer (1966), and its two parts, under a finite third moment, to Kolmogorov (1938) and Yaglom
(1947) respectively. K. B. Athreya and P. E. Ney, *Branching Processes*, Springer-Verlag, Berlin,
1972, Chapter I, Section 9 (not read; unverified). -/
theorem_wanted kolmogorov_yaglom_critical_galtonWatson (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : MathlibExt.Probability.GaltonWatson.mean ν = 1)
    (hvar : 0 < variance (fun k : ℕ => (k : ℝ)) ν) :
    let σ2 := variance (fun k : ℕ => (k : ℝ)) ν
    Tendsto (fun n : ℕ => (n : ℝ) * (MathlibExt.Probability.GaltonWatson.law ν n).real
      {k | 0 < k}) atTop (𝓝 (2 / σ2)) ∧
    ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n : ℕ => (MathlibExt.Probability.GaltonWatson.law ν n).real
          {k | 0 < k ∧ x < 2 * (k : ℝ) / ((n : ℝ) * σ2)} /
        (MathlibExt.Probability.GaltonWatson.law ν n).real {k | 0 < k})
        atTop (𝓝 (Real.exp (-x)))

end WantedExt.Biology.StructuredDemographyResourceDynamicsWanted
