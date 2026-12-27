/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.FiniteDist

/-!
# The assignment economy with coordination frictions

Workers of several types apply to firms of several types; a firm hires an applicant of the
highest type it receives, and the applications a firm receives from each worker type are Poisson,
so a planner who can only direct the application probabilities faces coordination frictions. This
file defines the economy, the application strategies and the queues they induce, the law of the
application counts at a firm, the queues of applicants, the aggregate output, feasibility, the
social optimum and the complementary slackness conditions with shadow values.

## Main statements

* `isStrategy_iff`, `isFeasible_iff`, `isSocialOptimum_iff`, `complementarySlackness_iff`: the
  predicates unfolded.
* `strategyQueue_def`, `applicationCountLaw_def`, `queueFrom_def`, `queueAbove_def`, `output_def`,
  `marginalProduct_def`: the functions unfolded.

## Conventions

* Worker types are `Fin M` and firm types `Fin N`; the page's type $m \in \{1, \dots, M\}$ is
  `m - 1`, a larger type being at least as productive.
* "Increasing" production is Mathlib's `Monotone` (non-decreasing) in each argument.
* `queueFrom q m n` is $Q_{m,n}$ and `queueAbove q m n` is $Q_{m+1,n}$, the empty sum $0$ (the
  page's $Q_{M+1,n}$) for the highest type.
* The page's $x_{0,n} = 0$ is built into `output`: a firm with no applicant contributes nothing.
* `output q` is defined for every real array `q`; for nonnegative queues it is the page's $Y(q)$.
* The Poisson mean of a queue entry is its `Real.toNNReal`, the entry itself when it is
  nonnegative.

Related declarations: `MathlibExt.Probability.FiniteDist.IsDist`,
`Cslib.Algorithms.Lean.MarkovDecision.IsRowStochastic`,
`WantedExt.Economics.DirectedSearchMarketWanted.DirectedSearchMarket`,
`MathlibExt.Economics.TwoLocationPlanningWanted.hireProb` and
`WantedExt.Economics.UrnBallHiringEmploymentWanted.UrnBallHiringEmploymentData.hireProb`.

## References

* [R. Shimer, *The assignment of workers to jobs in an economy with coordination
  frictions*][shimer2005assignment] (not read; unverified)
-/

public noncomputable section

open Real

namespace Domains.Economics.Labor.AssignmentCoordinationFrictions

/-- **Assignment economy with coordination frictions.** There are $M$ types of workers and $N$ types
of firms (jobs). Type-$m$ workers have measure $\mu_m > 0$ and type-$n$ firms have measure
$\nu_n > 0$. A type-$m$ worker and a type-$n$ firm produce $x_{m,n} \ge 0$ when matched, and an
unmatched agent produces nothing. The production function is increasing (non-decreasing) in each
argument. Here $M \ge 1$ and $N \ge 1$, and worker types are ordered so that a larger type is at
least as productive.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section II, participants and production)][shimer2005assignment] (not read; unverified). -/
structure AssignmentEconomy (M N : ℕ) where
  /-- There is at least one worker type. -/
  one_le_workerTypes : 1 ≤ M
  /-- There is at least one firm type. -/
  one_le_firmTypes : 1 ≤ N
  /-- The measure $\mu_m$ of type-$m$ workers. -/
  workerMeasure : Fin M → ℝ
  /-- The measure $\nu_n$ of type-$n$ firms. -/
  firmMeasure : Fin N → ℝ
  /-- The output $x_{m,n}$ of a type-$m$ worker matched with a type-$n$ firm. -/
  production : Fin M → Fin N → ℝ
  /-- Each worker type has positive measure. -/
  workerMeasure_pos : ∀ m, 0 < workerMeasure m
  /-- Each firm type has positive measure. -/
  firmMeasure_pos : ∀ n, 0 < firmMeasure n
  /-- Output is nonnegative. -/
  production_nonneg : ∀ m n, 0 ≤ production m n
  /-- Output is increasing (non-decreasing) in the worker type. -/
  production_mono_worker : ∀ n, Monotone fun m => production m n
  /-- Output is increasing (non-decreasing) in the firm type. -/
  production_mono_firm : ∀ m, Monotone (production m)

namespace AssignmentEconomy

variable {M N : ℕ} (E : AssignmentEconomy M N)

/-- **Application strategy.** The planner tells all type-$m$ workers to apply to a type-$n$ firm
with probability $p_{m,n}$, each worker applying to one firm: for every worker type $m$, the numbers
$p_{m,n}$ are nonnegative and sum to $1$ over the firm types $n$, that is, each row $(p_{m,n})_n$ is
a probability vector.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section III, job applications (1))][shimer2005assignment] (not read; unverified). -/
def IsStrategy (p : Fin M → Fin N → ℝ) : Prop :=
  ∀ m, MathlibExt.Probability.FiniteDist.IsDist (p m)

/-- **Strategies unfolded.** An array $p = (p_{m,n})$ of real numbers, indexed by the worker types
$m$ and the firm types $n$, is an application strategy exactly when, for every worker type $m$, the
numbers $p_{m,n}$ are nonnegative and sum to $1$ over the firm types $n$.

Source: derived here. -/
theorem isStrategy_iff (p : Fin M → Fin N → ℝ) :
    IsStrategy p ↔ ∀ m, MathlibExt.Probability.FiniteDist.IsDist (p m) :=
  Iff.rfl

/-- **Queue induced by a strategy.** For an array $p$ of real numbers, a worker type $m$ and a firm
type $n$, the induced queue is $\mu_m p_{m,n} / \nu_n$, with $\mu_m$ the measure of type-$m$ workers
and $\nu_n$ that of type-$n$ firms; when $p$ is an application strategy it is the queue
$q_{m,n} \ge 0$, the expected number of type-$m$ applications at a type-$n$ firm.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section III, queues (2))][shimer2005assignment] (not read; unverified). -/
def strategyQueue (p : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  E.workerMeasure m * p m n / E.firmMeasure n

/-- **The queue induced by a strategy, unfolded.** For an array $p$ of real numbers, a worker type
$m$ and a firm type $n$, the induced queue is $\mu_m p_{m,n} / \nu_n$, where $\mu_m$ is the measure
of type-$m$ workers and $\nu_n$ that of type-$n$ firms.

Source: derived here. -/
theorem strategyQueue_def (p : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    E.strategyQueue p m n = E.workerMeasure m * p m n / E.firmMeasure n := by
  unfold strategyQueue
  rfl

/-- **Law of the application counts at a firm.** For an array $q$ of real numbers and a firm type
$n$, the law of the application counts is the law of the numbers $(k_m)_m$ of applications of each
worker type $m$ at a type-$n$ firm: the counts are independent across worker types, and $k_m$ is
Poisson with mean $\max(q_{m,n}, 0)$, which is $q_{m,n}$ for nonnegative queues. It is the product
over the worker types of the Poisson laws with means $\max(q_{m,n}, 0)$. Reading the mean as
$\max(q_{m,n}, 0)$ is introduced here.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section III, job applications (1))][shimer2005assignment] (not read; unverified). -/
def applicationCountLaw (q : Fin M → Fin N → ℝ) (n : Fin N) : MeasureTheory.Measure (Fin M → ℕ) :=
  MeasureTheory.Measure.pi fun m => ProbabilityTheory.poissonMeasure (q m n).toNNReal

/-- **The law of the application counts, unfolded.** For an array $q$ of real numbers and a firm
type $n$, the law of the numbers $(k_m)_m$ of applications of each worker type $m$ at a type-$n$
firm is the product over the worker types of the Poisson laws with means $\max(q_{m,n}, 0)$.

Source: derived here. -/
theorem applicationCountLaw_def (q : Fin M → Fin N → ℝ) (n : Fin N) :
    applicationCountLaw q n =
      MeasureTheory.Measure.pi fun m => ProbabilityTheory.poissonMeasure (q m n).toNNReal := by
  unfold applicationCountLaw
  rfl

/-- **Queue of applicants of a given type or higher.** For queues $q_{m,n}$, the expected number of
type-$m$ applications at a type-$n$ firm, $Q_{m,n} = \sum_{m' = m}^{M} q_{m',n}$ is the queue of
applicants of type at least $m$ at a type-$n$ firm.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section III, queues (2))][shimer2005assignment] (not read; unverified). -/
def queueFrom (q : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  ∑ m' ∈ Finset.univ.filter fun m' => m ≤ m', q m' n

/-- **The queue of applicants of a given type or higher, unfolded.** For queues $q_{m',n}$, a
worker type $m$ and a firm type $n$, $Q_{m,n}$ is the sum of $q_{m',n}$ over the worker types
$m' \ge m$.

Source: derived here. -/
theorem queueFrom_def (q : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    queueFrom q m n = ∑ m' ∈ Finset.univ.filter fun m' => m ≤ m', q m' n := by
  unfold queueFrom
  rfl

/-- **Queue of applicants of a higher type.** For queues $q_{m,n}$,
$Q_{m+1,n} = \sum_{m' = m+1}^{M} q_{m',n}$ is the queue of applicants of a higher type than $m$ at
a type-$n$ firm; for the highest type it is the empty sum $0$.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section III, queues (2))][shimer2005assignment] (not read; unverified). -/
def queueAbove (q : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  ∑ m' ∈ Finset.univ.filter fun m' => m < m', q m' n

/-- **The queue of applicants of a higher type, unfolded.** For queues $q_{m',n}$, a worker type
$m$ and a firm type $n$, $Q_{m+1,n}$ is the sum of $q_{m',n}$ over the worker types $m' > m$; for
the highest type it is the empty sum $0$.

Source: derived here. -/
theorem queueAbove_def (q : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    queueAbove q m n = ∑ m' ∈ Finset.univ.filter fun m' => m < m', q m' n := by
  unfold queueAbove
  rfl

/-- **Aggregate output.** For an array $q$ of real numbers, with $\nu_n$ the measure of type-$n$
firms, $x_{m,n}$ the production and $Q_{m+1,n}$ the sum of the entries $q_{m',n}$ over the types
$m' > m$, the aggregate output is
$Y(q) = \sum_{n=1}^{N} \nu_n \sum_{m=1}^{M} e^{-Q_{m+1,n}} (1 - e^{-q_{m,n}})\, x_{m,n}$. The
formula is defined for every real array; for nonnegative queues it is the aggregate output of the
economy.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section III, job applications (1), queues (2) and output (3))][shimer2005assignment]
(not read; unverified). -/
def output (q : Fin M → Fin N → ℝ) : ℝ :=
  ∑ n, E.firmMeasure n *
    ∑ m, exp (-queueAbove q m n) * (1 - exp (-q m n)) * E.production m n

/-- **Aggregate output, unfolded.** For an array $q$ of real numbers, the aggregate output is
$Y(q) = \sum_{n=1}^{N} \nu_n \sum_{m=1}^{M} e^{-Q_{m+1,n}} (1 - e^{-q_{m,n}})\, x_{m,n}$, with
$\nu_n$ the measure of type-$n$ firms, $x_{m,n}$ the production and $Q_{m+1,n}$ the sum of
$q_{m',n}$ over the worker types $m' > m$.

Source: derived here. -/
theorem output_def (q : Fin M → Fin N → ℝ) :
    E.output q = ∑ n, E.firmMeasure n *
      ∑ m, exp (-queueAbove q m n) * (1 - exp (-q m n)) * E.production m n := by
  unfold output
  rfl

/-- **Feasibility.** With $\mu_m$ the measure of type-$m$ workers and $\nu_n$ that of type-$n$
firms, an array of queues $q$ is feasible if $q_{m,n} \ge 0$ for all $m$ and $n$ and
$\sum_{n=1}^{N} \nu_n q_{m,n} = \mu_m$ for every $m$.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section III, the resource constraint (4))][shimer2005assignment] (not read; unverified). -/
def IsFeasible (q : Fin M → Fin N → ℝ) : Prop :=
  (∀ m n, 0 ≤ q m n) ∧ ∀ m, ∑ n, E.firmMeasure n * q m n = E.workerMeasure m

/-- **Feasibility unfolded.** An array of queues $q$ is feasible exactly when $q_{m,n} \ge 0$ for
all worker types $m$ and firm types $n$ and $\sum_{n=1}^{N} \nu_n q_{m,n} = \mu_m$ for every $m$,
where $\mu_m$ is the measure of type-$m$ workers and $\nu_n$ that of type-$n$ firms.

Source: derived here. -/
theorem isFeasible_iff (q : Fin M → Fin N → ℝ) :
    E.IsFeasible q ↔ (∀ m n, 0 ≤ q m n) ∧ ∀ m, ∑ n, E.firmMeasure n * q m n = E.workerMeasure m :=
  Iff.rfl

/-- **Social optimum.** With $\mu_m$ the measure of type-$m$ workers, $\nu_n$ that of type-$n$
firms, $x_{m,n}$ the production and $Q_{m+1,n}$ the sum of $q_{m',n}$ over the worker types
$m' > m$, a social optimum is an array of queues $q$ that is feasible, that is $q_{m,n} \ge 0$ for
all $m$ and $n$ and $\sum_{n} \nu_n q_{m,n} = \mu_m$ for every $m$, with $Y(q) \ge Y(q')$ for every
feasible array $q'$, where $Y$ is the aggregate output
$Y(q) = \sum_{n} \nu_n \sum_{m} e^{-Q_{m+1,n}} (1 - e^{-q_{m,n}})\, x_{m,n}$.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section III)][shimer2005assignment] (not read; unverified). -/
def IsSocialOptimum (q : Fin M → Fin N → ℝ) : Prop :=
  E.IsFeasible q ∧ ∀ q', E.IsFeasible q' → E.output q' ≤ E.output q

/-- **Social optima unfolded.** With $\mu_m$ the measure of type-$m$ workers, $\nu_n$ that of
type-$n$ firms, $x_{m,n}$ the production and $Q_{m+1,n}$ the sum of $q_{m',n}$ over the worker
types $m' > m$, an array of queues $q$ is a social optimum exactly when it is feasible, that is
$q_{m,n} \ge 0$ for all $m$ and $n$ and $\sum_{n} \nu_n q_{m,n} = \mu_m$ for every $m$, and
$Y(q') \le Y(q)$ for every feasible array $q'$, where $Y$ is the aggregate output
$Y(q) = \sum_{n} \nu_n \sum_{m} e^{-Q_{m+1,n}} (1 - e^{-q_{m,n}})\, x_{m,n}$.

Source: derived here. -/
theorem isSocialOptimum_iff (q : Fin M → Fin N → ℝ) :
    E.IsSocialOptimum q ↔ E.IsFeasible q ∧ ∀ q', E.IsFeasible q' → E.output q' ≤ E.output q :=
  Iff.rfl

/-- **Marginal product of an application.** For queues $q_{m,n}$, with $x_{m,n}$ the production and
$Q_{m,n}$ the queue of applicants of type at least $m$ at a type-$n$ firm, the marginal product of
a type-$m$ application at a type-$n$ firm is
$e^{-Q_{m,n}} x_{m,n} - \sum_{m'=1}^{m-1} e^{-Q_{m'+1,n}} (1 - e^{-q_{m',n}})\, x_{m',n}$.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section III, the first-order condition (6))][shimer2005assignment] (not read; unverified). -/
def marginalProduct (q : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  exp (-queueFrom q m n) * E.production m n -
    ∑ m' ∈ Finset.univ.filter fun m' => m' < m,
      exp (-queueAbove q m' n) * (1 - exp (-q m' n)) * E.production m' n

/-- **The marginal product of an application, unfolded.** For queues $q$, a worker type $m$ and a
firm type $n$, the marginal product of a type-$m$ application at a type-$n$ firm is
$e^{-Q_{m,n}} x_{m,n} - \sum_{m' < m} e^{-Q_{m'+1,n}} (1 - e^{-q_{m',n}})\, x_{m',n}$, with $x$ the
production, $Q_{m,n}$ the sum of the queues over the worker types at least $m$ and $Q_{m'+1,n}$ the
sum over the worker types above $m'$.

Source: derived here. -/
theorem marginalProduct_def (q : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N) :
    E.marginalProduct q m n = exp (-queueFrom q m n) * E.production m n -
      ∑ m' ∈ Finset.univ.filter fun m' => m' < m,
        exp (-queueAbove q m' n) * (1 - exp (-q m' n)) * E.production m' n := by
  unfold marginalProduct
  rfl

/-- **Complementary slackness conditions.** With $x_{m,n}$ the production and $Q_{m,n}$ the queue of
applicants of type at least $m$ at a type-$n$ firm, an array of queues $q$ and shadow values
$v = (v_1, \dots, v_M) \in \mathbb{R}^M$ satisfy the complementary slackness conditions if, for all
$m$ and $n$,
$v_m \ge e^{-Q_{m,n}} x_{m,n} - \sum_{m'=1}^{m-1} e^{-Q_{m'+1,n}} (1 - e^{-q_{m',n}})\, x_{m',n}$,
the marginal product of a type-$m$ application at a type-$n$ firm, with equality whenever
$q_{m,n} > 0$.

Source: [R. Shimer, *The assignment of workers to jobs in an economy with coordination frictions*
(Section III, the first-order condition (6))][shimer2005assignment] (not read; unverified). -/
def ComplementarySlackness (q : Fin M → Fin N → ℝ) (v : Fin M → ℝ) : Prop :=
  ∀ m n, E.marginalProduct q m n ≤ v m ∧ (0 < q m n → v m = E.marginalProduct q m n)

/-- **Complementary slackness unfolded.** With $x_{m,n}$ the production, $Q_{m,n}$ the sum of
$q_{m',n}$ over the worker types $m' \ge m$ and $Q_{m'+1,n}$ the sum over the worker types above
$m'$, queues $q$ and shadow values $v = (v_m)_m$ satisfy the complementary slackness conditions
exactly when, for all worker types $m$ and firm types $n$, the marginal product of a type-$m$
application at a type-$n$ firm,
$e^{-Q_{m,n}} x_{m,n} - \sum_{m' < m} e^{-Q_{m'+1,n}} (1 - e^{-q_{m',n}})\, x_{m',n}$, is at most
$v_m$, with equality whenever $q_{m,n} > 0$.

Source: derived here. -/
theorem complementarySlackness_iff (q : Fin M → Fin N → ℝ) (v : Fin M → ℝ) :
    E.ComplementarySlackness q v ↔
      ∀ m n, E.marginalProduct q m n ≤ v m ∧ (0 < q m n → v m = E.marginalProduct q m n) :=
  Iff.rfl

end AssignmentEconomy

end Domains.Economics.Labor.AssignmentCoordinationFrictions
