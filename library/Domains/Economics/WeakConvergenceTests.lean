/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.UnitInterval

/-!
# Tests under a weak convergence assumption

The setting of efficient tests under a weak convergence assumption, its models and its tests: in
the limiting problem, the level, the weighted average power and two optional constraints of a
test; in the sample problem, the law of the statistic, the models under which the statistic
converges weakly to its limiting law, the weighted average power of a sequence of tests, the class
of tests whose asymptotic rejection probabilities under the null hypothesis are at most the level
in every model of interest, and the asymptotic analogues of the two constraints.
-/

public section

namespace Domains.Economics.WeakConvergenceTests

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- **Setting for tests under a weak convergence assumption.** Let $\Theta$ be a parameter space
with a σ-algebra and with subsets $\Theta_0$ and $\Theta_1$, let $S$ be a space with a σ-algebra,
and let $n$ be a natural number. For each sample size $T$ the data $Y_T$ take values in
$\mathbb R^{nT}$, a measurable map $h_T : \mathbb R^{nT} \to S$ is fixed, and $X_T = h_T(Y_T)$.
Let $\{P(\theta) : \theta \in \Theta\}$ be probability measures on $S$ that are mutually
equivalent: each $P(\theta)$ is absolutely continuous with respect to each $P(\theta')$. Fix
$\theta_0 \in \Theta$ and put $\mu_P = P(\theta_0)$.

Taking the map $\theta \mapsto P(\theta)$ to be measurable, so that the $P(\theta)$ form a Markov
kernel from $\Theta$ to $S$, and taking the sample sizes to be all natural numbers $T$, including
$T = 0$, are introduced here. The setting does not require the page's assumptions that $\Theta$ is
a metric space, with its Borel σ-algebra, that $\Theta = \Theta_0 \cup \Theta_1$, and that $S$ is a
complete separable metric space with its Borel σ-algebra.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
structure Setting (Θ S : Type*) [MeasurableSpace Θ] [MeasurableSpace S] (n : ℕ) where
  /-- The parameters $\Theta_0$ of the null hypothesis. -/
  nullSet : Set Θ
  /-- The parameters $\Theta_1$ of the alternative. -/
  altSet : Set Θ
  /-- The measurable map $h_T$ from the data at sample size $T$ to the statistic $X_T$. -/
  statistic : (T : ℕ) → {g : (Fin (n * T) → ℝ) → S // Measurable g}
  /-- The limiting laws $P(\theta)$ of the statistic, a Markov kernel. -/
  limit : {κ : Kernel Θ S // IsMarkovKernel κ}
  /-- The limiting laws are mutually equivalent. -/
  absolutelyContinuous_limit : ∀ θ θ', limit.1 θ ≪ limit.1 θ'
  /-- The parameter $\theta_0$, with $\mu_P = P(\theta_0)$. -/
  base : Θ

/-- **Models.** Let $\Theta$ be a parameter space with a σ-algebra and let $n$ be a natural number;
for each sample size $T$ the data take values in $\mathbb R^{nT}$. A model $m$ is a sequence of
families $\{F_T(m, \theta) : \theta \in \Theta\}$ of probability measures on the Borel sets of
$\mathbb R^{nT}$ such that $\theta \mapsto F_T(m, \theta)(A)$ is measurable for every Borel set $A$,
that is, a sequence of Markov kernels from $\Theta$ to $\mathbb R^{nT}$.

Taking the sample sizes to be all natural numbers $T$, including $T = 0$, is introduced here.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
structure Model (Θ : Type*) [MeasurableSpace Θ] (n : ℕ) where
  /-- The laws $F_T(m, \theta)$ of the data at sample size $T$. -/
  law : (T : ℕ) → Kernel Θ (Fin (n * T) → ℝ)
  /-- Each law $F_T(m, \theta)$ is a probability measure. -/
  isMarkovKernel_law : ∀ T, IsMarkovKernel (law T)

/-- **Tests in the limiting problem.** Let $S$ be a space with a σ-algebra. A test in the limiting
problem is a measurable function $\varphi_S : S \to [0, 1]$.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
structure LimitingTest (S : Type*) [MeasurableSpace S] where
  /-- The rejection probability $\varphi_S(s)$ at each value $s$ of the statistic. -/
  toFun : S → I
  /-- The test is measurable. -/
  measurable : Measurable toFun

/-- **Tests in the sample problem.** Let $n$ be a natural number; for each sample size $T$ the data
take values in $\mathbb R^{nT}$. A test in the sample problem is a sequence of measurable functions
$\varphi_T : \mathbb R^{nT} \to [0, 1]$.

Taking the sample sizes to be all natural numbers $T$, including $T = 0$, is introduced here.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
structure SampleTest (n : ℕ) where
  /-- The rejection probability $\varphi_T(y)$ at each value $y$ of the data at sample size $T$. -/
  toFun : (T : ℕ) → (Fin (n * T) → ℝ) → I
  /-- Each $\varphi_T$ is measurable. -/
  measurable : ∀ T, Measurable (toFun T)

variable {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S] {n : ℕ}

/-- **Constraint functions.** Let $S$ be a space with a topology and a σ-algebra, and let $\mu_P$ be
a measure on $S$; on the page, $\mu_P = P(\theta_0)$ is the limiting law at a fixed parameter
$\theta_0$. A constraint function is a bounded function $f_S : S \to \mathbb{R}$ that is continuous
at $\mu_P$-almost every point of $S$; the sets $\mathcal F_S$ of the constraints (6) and (11)
consist of such functions.

Requiring a constraint function to be measurable is introduced here. The definition does not
require the page's assumption that $S$ is a complete separable metric space with its Borel
σ-algebra.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
structure ConstraintFunction [TopologicalSpace S] (μ : Measure S) where
  /-- The function $f_S$. -/
  toFun : S → ℝ
  /-- The function is measurable. -/
  measurable : Measurable toFun
  /-- The function is bounded. -/
  bounded : ∃ C, ∀ x, |toFun x| ≤ C
  /-- The function is continuous at $\mu_P$-almost every point. -/
  ae_continuousAt : ∀ᵐ x ∂μ, ContinuousAt toFun x

namespace LimitingTest

/-- **Level of a test in the limiting problem.** Let $\Theta$ be a parameter space and $S$ a space,
each with a σ-algebra, let $\{P(\theta) : \theta \in \Theta\}$ be the limiting laws, probability
measures on $S$, let $\Theta_0 \subseteq \Theta$ be the parameters of the null hypothesis, and let
$\alpha \in \mathbb{R}$. A test $\varphi_S$ in the limiting problem has level $\alpha$ if
$\sup_{\theta \in \Theta_0} \int \varphi_S\, dP(\theta) \le \alpha$, that is, if
$\int \varphi_S\, dP(\theta) \le \alpha$ for every $\theta \in \Theta_0$.

Taking the map $\theta \mapsto P(\theta)$ to be measurable, so that the $P(\theta)$ form a Markov
kernel from $\Theta$ to $S$, is introduced here. The definition does not require the page's
assumptions that $\Theta$ is a metric space, that $S$ is a complete separable metric space and that
the $P(\theta)$ are mutually equivalent.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
def HasLevel (P : {κ : Kernel Θ S // IsMarkovKernel κ}) (Θ₀ : Set Θ) (α : ℝ)
    (φ : LimitingTest S) : Prop :=
  ∀ θ ∈ Θ₀, ∫ x, (φ.toFun x : ℝ) ∂P.1 θ ≤ α

/-- **Weighted average power in the limiting problem.** Let $\Theta$ be a parameter space and $S$ a
space, each with a σ-algebra, let $\{P(\theta) : \theta \in \Theta\}$ be the limiting laws,
probability measures on $S$, let $\Theta_1 \subseteq \Theta$ be the parameters of the alternative,
and let $w$ be a probability measure on $\Theta_1$. The weighted average power of a test
$\varphi_S$ in the limiting problem is

$$
\mathrm{WAP}(\varphi_S) = \int \Bigl(\int \varphi_S\, dP(\theta)\Bigr) dw(\theta).
$$

Taking the map $\theta \mapsto P(\theta)$ to be measurable, so that the $P(\theta)$ form a Markov
kernel from $\Theta$ to $S$, is introduced here. The definition does not require the page's
assumptions that $\Theta$ is a metric space, that $S$ is a complete separable metric space and that
the $P(\theta)$ are mutually equivalent.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
noncomputable def weightedAveragePower (P : {κ : Kernel Θ S // IsMarkovKernel κ}) {Θ₁ : Set Θ}
    (w : ProbabilityMeasure Θ₁) (φ : LimitingTest S) : ℝ :=
  ∫ θ, ∫ x, (φ.toFun x : ℝ) ∂P.1 θ ∂(w : Measure Θ₁)

/-- **Power constraint in the limiting problem.** Let $\Theta$ be a parameter space and $S$ a space,
each with a σ-algebra, let $\{P(\theta) : \theta \in \Theta\}$ be the limiting laws, probability
measures on $S$, let $\Theta_1 \subseteq \Theta$ be the parameters of the alternative, and let
$\pi_0$ be a real function on $\Theta_1$. A test $\varphi_S$ in the limiting problem satisfies the
constraint (5) if $\int \varphi_S\, dP(\theta) \ge \pi_0(\theta)$ for all $\theta \in \Theta_1$.

Taking the map $\theta \mapsto P(\theta)$ to be measurable, so that the $P(\theta)$ form a Markov
kernel from $\Theta$ to $S$, is introduced here. The definition does not require the page's
assumptions that $\Theta$ is a metric space, that $S$ is a complete separable metric space and that
the $P(\theta)$ are mutually equivalent.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
def PowerConstraint (P : {κ : Kernel Θ S // IsMarkovKernel κ}) {Θ₁ : Set Θ} (π₀ : Θ₁ → ℝ)
    (φ : LimitingTest S) : Prop :=
  ∀ θ : Θ₁, π₀ θ ≤ ∫ x, (φ.toFun x : ℝ) ∂P.1 θ

/-- **Moment constraint in the limiting problem.** Let $\Theta$ be a parameter space and $S$ a
space, each with a σ-algebra, let $\{P(\theta) : \theta \in \Theta\}$ be the limiting laws,
probability measures on $S$, let $\alpha \in \mathbb{R}$, let $\bar\Theta_0$ be a set of parameters
and let $\mathcal F_S$ be a set of bounded measurable functions $f_S : S \to \mathbb{R}$. A test
$\varphi_S$ in the limiting problem satisfies the constraint (6) if
$\int (\varphi_S - \alpha) f_S\, dP(\theta) = 0$ for all $\theta \in \bar\Theta_0$ and
$f_S \in \mathcal F_S$.

Taking the map $\theta \mapsto P(\theta)$ to be measurable, so that the $P(\theta)$ form a Markov
kernel from $\Theta$ to $S$, and requiring the functions of $\mathcal F_S$ to be measurable are
introduced here. The definition does not require the page's assumptions that $\Theta$ is a metric
space, that $S$ is a complete separable metric space, that the $P(\theta)$ are mutually
equivalent, that $\bar\Theta_0 \subseteq \Theta_0$, and that the functions of $\mathcal F_S$ are
continuous at $\mu_P$-almost every point, where $\mu_P = P(\theta_0)$ for a fixed parameter
$\theta_0$.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
def MomentConstraint (P : {κ : Kernel Θ S // IsMarkovKernel κ}) (α : ℝ) (Θ₀' : Set Θ)
    (F : Set {f : S → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C}) (φ : LimitingTest S) : Prop :=
  ∀ θ ∈ Θ₀', ∀ f ∈ F, ∫ x, ((φ.toFun x : ℝ) - α) * f.1 x ∂P.1 θ = 0

-- The clauses of the limiting-problem notions, for use outside this module.
theorem hasLevel_iff {P : {κ : Kernel Θ S // IsMarkovKernel κ}} {Θ₀ : Set Θ} {α : ℝ}
    {φ : LimitingTest S} :
    φ.HasLevel P Θ₀ α ↔ ∀ θ ∈ Θ₀, ∫ x, (φ.toFun x : ℝ) ∂P.1 θ ≤ α :=
  Iff.rfl

theorem weightedAveragePower_eq (P : {κ : Kernel Θ S // IsMarkovKernel κ}) {Θ₁ : Set Θ}
    (w : ProbabilityMeasure Θ₁) (φ : LimitingTest S) :
    φ.weightedAveragePower P w = ∫ θ, ∫ x, (φ.toFun x : ℝ) ∂P.1 θ ∂(w : Measure Θ₁) := by
  rw [weightedAveragePower]

theorem powerConstraint_iff {P : {κ : Kernel Θ S // IsMarkovKernel κ}} {Θ₁ : Set Θ} {π₀ : Θ₁ → ℝ}
    {φ : LimitingTest S} : φ.PowerConstraint P π₀ ↔ ∀ θ : Θ₁, π₀ θ ≤ ∫ x, (φ.toFun x : ℝ) ∂P.1 θ :=
  Iff.rfl

theorem momentConstraint_iff {P : {κ : Kernel Θ S // IsMarkovKernel κ}} {α : ℝ} {Θ₀' : Set Θ}
    {F : Set {f : S → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C}} {φ : LimitingTest S} :
    φ.MomentConstraint P α Θ₀' F ↔
      ∀ θ ∈ Θ₀', ∀ f ∈ F, ∫ x, ((φ.toFun x : ℝ) - α) * f.1 x ∂P.1 θ = 0 :=
  Iff.rfl

end LimitingTest

namespace Model

/-- **Law of the statistic.** Let $\Theta$ be a parameter space and $S$ a space, each with a
σ-algebra, let $n$ be a natural number, and for each sample size $T$ let
$h_T : \mathbb R^{nT} \to S$ be a measurable map, with statistic $X_T = h_T(Y_T)$ of the data $Y_T$.
For a model $m$, let $F_T(m, \theta)$ be the law of the data at sample size $T$ under the model $m$
and the parameter $\theta$. Then $P_T(m, \theta)$ is the law of $X_T$ under $F_T(m, \theta)$: the
image of $F_T(m, \theta)$ under $h_T$, a probability measure on $S$.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
noncomputable def statisticLaw (m : Model Θ n)
    (h : (T : ℕ) → {g : (Fin (n * T) → ℝ) → S // Measurable g}) (T : ℕ) (θ : Θ) :
    ProbabilityMeasure S :=
  have := m.isMarkovKernel_law T
  ⟨(m.law T θ).map (h T).1, inferInstance⟩

-- The law of the statistic as a measure, for use outside this module.
theorem coe_statisticLaw (m : Model Θ n) (h : (T : ℕ) → {g : (Fin (n * T) → ℝ) → S // Measurable g})
    (T : ℕ) (θ : Θ) : (m.statisticLaw h T θ : Measure S) = (m.law T θ).map (h T).1 := by
  rw [statisticLaw]
  rfl

end Model

/-- **Models under which the statistic converges weakly.** Let $\Theta$ be a parameter space with a
σ-algebra, let $S$ be a space with a topology and a σ-algebra in which open sets are measurable, let
$n$ be a natural number, let $\{P(\theta) : \theta \in \Theta\}$ be the limiting laws, probability
measures on $S$, and for each sample size $T$ let $h_T : \mathbb R^{nT} \to S$ be a measurable map,
with statistic $X_T = h_T(Y_T)$. For a model $m$, let $F_T(m, \theta)$ be the law of the data at
sample size $T$ under the model $m$ and the parameter $\theta$, and let $P_T(m, \theta)$ be the law
of $X_T$ under $F_T(m, \theta)$. The class of models of interest is

$$
\mathcal M = \{ m : P_T(m, \theta) \to P(\theta) \text{ weakly for every } \theta \in \Theta \},
$$

the models under which the law of the statistic converges weakly to its limiting law as
$T \to \infty$. Weak convergence of probability measures $\mu_T \to \mu$ on $S$ means
$\int f\, d\mu_T \to \int f\, d\mu$ for every bounded continuous function $f$ on $S$.

Taking the map $\theta \mapsto P(\theta)$ to be measurable, so that the $P(\theta)$ form a Markov
kernel from $\Theta$ to $S$, is introduced here. The definition does not require the page's
assumptions that $\Theta$ is a metric space, that $S$ is a complete separable metric space and that
the $P(\theta)$ are mutually equivalent.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
def models [TopologicalSpace S] [OpensMeasurableSpace S] (P : {κ : Kernel Θ S // IsMarkovKernel κ})
    (h : (T : ℕ) → {g : (Fin (n * T) → ℝ) → S // Measurable g}) : Set (Model Θ n) :=
  {m | ∀ θ, Tendsto (fun T => m.statisticLaw h T θ) atTop
    (𝓝 ⟨P.1 θ, P.2.isProbabilityMeasure θ⟩)}

/-- **Tests of asymptotic level.** Let $\Theta$ be a parameter space with a σ-algebra, let $n$ be a
natural number, let $\Theta_0 \subseteq \Theta$ be the parameters of the null hypothesis, let
$\alpha \in \mathbb{R}$, and let $\mathcal M$ be a class of models; on the page, $\mathcal M$ is the
class of models of interest, under which the statistic converges weakly to its limiting law. For a
model $m$, let $F_T(m, \theta)$ be the law of the data at sample size $T$ under the model $m$ and
the parameter $\theta$. The class $\mathcal C$ consists of the tests $(\varphi_T)$ in the sample
problem that satisfy, for every model $m \in \mathcal M$,

$$
\sup_{\theta \in \Theta_0} \limsup_{T \to \infty} \int \varphi_T\, dF_T(m, \theta) \le \alpha,
$$

that is, $\limsup_{T \to \infty} \int \varphi_T\, dF_T(m, \theta) \le \alpha$ for every
$\theta \in \Theta_0$.

The definition does not require $\mathcal M$ to be the class of models of interest, nor the page's
assumption that $\Theta$ is a metric space.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
def testClass (ℳ : Set (Model Θ n)) (Θ₀ : Set Θ) (α : ℝ) : Set (SampleTest n) :=
  {φ | ∀ m ∈ ℳ, ∀ θ ∈ Θ₀, limsup (fun T => ∫ y, (φ.toFun T y : ℝ) ∂m.law T θ) atTop ≤ α}

-- The clauses of the sample-problem classes, for use outside this module.
theorem mem_models_iff [TopologicalSpace S] [OpensMeasurableSpace S]
    {P : {κ : Kernel Θ S // IsMarkovKernel κ}}
    {h : (T : ℕ) → {g : (Fin (n * T) → ℝ) → S // Measurable g}} {m : Model Θ n} :
    m ∈ models P h ↔
      ∀ θ, Tendsto (fun T => m.statisticLaw h T θ) atTop (𝓝 ⟨P.1 θ, P.2.isProbabilityMeasure θ⟩) :=
  Iff.rfl

theorem mem_testClass_iff {ℳ : Set (Model Θ n)} {Θ₀ : Set Θ} {α : ℝ} {φ : SampleTest n} :
    φ ∈ testClass ℳ Θ₀ α ↔
      ∀ m ∈ ℳ, ∀ θ ∈ Θ₀, limsup (fun T => ∫ y, (φ.toFun T y : ℝ) ∂m.law T θ) atTop ≤ α :=
  Iff.rfl

namespace SampleTest

/-- **Weighted average power in the sample problem.** Let $\Theta$ be a parameter space with a
σ-algebra, let $n$ be a natural number, let $\Theta_1 \subseteq \Theta$ be the parameters of the
alternative, let $w$ be a probability measure on $\Theta_1$, let $m$ be a model, and let
$F_T(m, \theta)$ be the law of the data at sample size $T$ under the model $m$ and the parameter
$\theta$. The weighted average power at sample size $T$ of a test $(\varphi_T)$ in the sample
problem is

$$
\mathrm{WAP}_T(\varphi_T, m) = \int \Bigl(\int \varphi_T\, dF_T(m, \theta)\Bigr) dw(\theta).
$$

The definition does not require the page's assumption that $\Theta$ is a metric space.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
noncomputable def weightedAveragePower {Θ₁ : Set Θ} (w : ProbabilityMeasure Θ₁) (m : Model Θ n)
    (φ : SampleTest n) (T : ℕ) : ℝ :=
  ∫ θ, ∫ y, (φ.toFun T y : ℝ) ∂m.law T θ ∂(w : Measure Θ₁)

/-- **Asymptotic power constraint.** Let $\Theta$ be a parameter space with a σ-algebra, let $n$ be
a natural number, let $\Theta_1 \subseteq \Theta$ be the parameters of the alternative, let $\pi_0$
be a real function on $\Theta_1$, and let $\mathcal M$ be a class of models; on the page,
$\mathcal M$ is the class of models of interest, under which the statistic converges weakly to its
limiting law. For a model $m$, let $F_T(m, \theta)$ be the law of the data at sample size $T$ under
the model $m$ and the parameter $\theta$. A test $(\varphi_T)$ in the sample problem satisfies the
constraint (10) if, for every model $m \in \mathcal M$,
$\liminf_{T \to \infty} \int \varphi_T\, dF_T(m, \theta) \ge \pi_0(\theta)$ for all
$\theta \in \Theta_1$.

The definition does not require $\mathcal M$ to be the class of models of interest, nor the page's
assumption that $\Theta$ is a metric space.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
def AsymptoticPowerConstraint (ℳ : Set (Model Θ n)) {Θ₁ : Set Θ} (π₀ : Θ₁ → ℝ)
    (φ : SampleTest n) : Prop :=
  ∀ m ∈ ℳ, ∀ θ : Θ₁, π₀ θ ≤ liminf (fun T => ∫ y, (φ.toFun T y : ℝ) ∂m.law T θ) atTop

/-- **Asymptotic moment constraint.** Let $\Theta$ be a parameter space and $S$ a space, each with a
σ-algebra, let $n$ be a natural number, for each sample size $T$ let $h_T : \mathbb R^{nT} \to S$ be
a measurable map, let $\alpha \in \mathbb{R}$, let $\bar\Theta_0$ be a set of parameters, let
$\mathcal F_S$ be a set of bounded measurable functions $f_S : S \to \mathbb{R}$, and let
$\mathcal M$ be a class of models; on the page, $\mathcal M$ is the class of models of interest,
under which the statistic converges weakly to its limiting law. For a model $m$, let
$F_T(m, \theta)$ be the law of the data at sample size $T$ under the model $m$ and the parameter
$\theta$. A test $(\varphi_T)$ in the sample problem satisfies the constraint (11) if, for every
model $m \in \mathcal M$,

$$
\lim_{T \to \infty} \int (\varphi_T - \alpha)(f_S \circ h_T)\, dF_T(m, \theta) = 0
$$

for all $\theta \in \bar\Theta_0$ and $f_S \in \mathcal F_S$.

Requiring the functions of $\mathcal F_S$ to be measurable is introduced here. The definition does
not require $\mathcal M$ to be the class of models of interest, nor the page's assumptions that
$\Theta$ is a metric space, that $S$ is a complete separable metric space, that
$\bar\Theta_0 \subseteq \Theta_0$, and that the functions of $\mathcal F_S$ are continuous at
$\mu_P$-almost every point, where $\mu_P = P(\theta_0)$ is the limiting law at a fixed parameter
$\theta_0$.

Source: as defined on the repository page [Tests under a weak convergence
assumption](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/time-series-identification/efficient-tests-under-weak-convergence/testing-under-a-weak-convergence-assumption.md),
which credits [U. K. Müller, *Efficient tests under a weak convergence assumption* (Section 2.1
(setup, model (2) and the equivalence of the $P(\theta)$), Section 2.2 (the limiting problem (3),
weighted average power (4), constraints (5)–(6)), Section 2.3 ($\mathrm{WAP}_T$, the class
$\mathcal M$ in (7) and the constraint (8)) and Section 2.4 (constraints
(10)–(11)))][muller2011efficient] (not read; unverified). -/
def AsymptoticMomentConstraint (ℳ : Set (Model Θ n))
    (h : (T : ℕ) → {g : (Fin (n * T) → ℝ) → S // Measurable g}) (α : ℝ) (Θ₀' : Set Θ)
    (F : Set {f : S → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C}) (φ : SampleTest n) : Prop :=
  ∀ m ∈ ℳ, ∀ θ ∈ Θ₀', ∀ f ∈ F,
    Tendsto (fun T => ∫ y, ((φ.toFun T y : ℝ) - α) * f.1 ((h T).1 y) ∂m.law T θ) atTop (𝓝 0)

-- The clauses of the sample-problem notions, for use outside this module.
theorem weightedAveragePower_eq {Θ₁ : Set Θ} (w : ProbabilityMeasure Θ₁) (m : Model Θ n)
    (φ : SampleTest n) (T : ℕ) :
    φ.weightedAveragePower w m T = ∫ θ, ∫ y, (φ.toFun T y : ℝ) ∂m.law T θ ∂(w : Measure Θ₁) := by
  rw [weightedAveragePower]

theorem asymptoticPowerConstraint_iff {ℳ : Set (Model Θ n)} {Θ₁ : Set Θ} {π₀ : Θ₁ → ℝ}
    {φ : SampleTest n} :
    φ.AsymptoticPowerConstraint ℳ π₀ ↔
      ∀ m ∈ ℳ, ∀ θ : Θ₁, π₀ θ ≤ liminf (fun T => ∫ y, (φ.toFun T y : ℝ) ∂m.law T θ) atTop :=
  Iff.rfl

theorem asymptoticMomentConstraint_iff {ℳ : Set (Model Θ n)}
    {h : (T : ℕ) → {g : (Fin (n * T) → ℝ) → S // Measurable g}} {α : ℝ} {Θ₀' : Set Θ}
    {F : Set {f : S → ℝ // Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C}} {φ : SampleTest n} :
    φ.AsymptoticMomentConstraint ℳ h α Θ₀' F ↔ ∀ m ∈ ℳ, ∀ θ ∈ Θ₀', ∀ f ∈ F,
      Tendsto (fun T => ∫ y, ((φ.toFun T y : ℝ) - α) * f.1 ((h T).1 y) ∂m.law T θ) atTop (𝓝 0) :=
  Iff.rfl

end SampleTest

end Domains.Economics.WeakConvergenceTests
