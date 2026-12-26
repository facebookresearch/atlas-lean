/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Probability.FiniteWeight
public import MathlibExt.Probability.SpinGlass.SherringtonKirkpatrick
import MathlibExt.Analysis.Convex.FinsetSum
import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds

/-!
# Kernel-smoothed and total-variation neighbourhood selection for time-varying Ising networks

Binary observations $x^t \in \{-1, 1\}^V$ of the nodes of a finite set $V$ (genes, say) are taken
at the points $t$ of the grid $\mathcal T_n = \{1/n, 2/n, \dots, 1\}$, $n \ge 1$, one at each point
and independently, from pairwise Ising laws whose couplings $\theta^t$ depend on $t$. The graph of
a law joins the pairs of nodes with nonzero coupling. For a node $u$, the conditional law of $x_u$
given the other coordinates is logistic in $\langle \theta_u, x_{\setminus u} \rangle =
\sum_{v \ne u} \theta_{uv} x_v$, and the couplings $\theta_u$ of $u$ are estimated by minimizing a
penalized negative conditional log-likelihood: weighted by a kernel in time with an $\ell_1$
penalty (*smooth*), or jointly over the grid with an $\ell_1$ penalty and a total-variation penalty
on the changes between consecutive grid points (*TV*). The node-wise estimates are combined into a
graph by AND or OR.

## Main definitions

* `isingLaw`: the pairwise Ising law on $\{-1, 1\}^V$, a configuration being a Boolean vector
  with `true` for the spin $1$ and `false` for $-1$; `sampleLaw`: the joint law of independent
  observations, one at each grid point.
* `nodeCouplings`, `couplingGraph`: the couplings $\theta_u$ of a node and the graph of the
  nonzero couplings.
* `condLogLik`: the conditional log-likelihood $\gamma(\theta_u; x)$ of a node on spin vectors
  $x \in \{-1, 1\}^V$ (`log_isingLaw_div_marginal`), and its algebraic extension to real vectors
  $x$. The convexity theorems hold for all real vectors, the log-loss identities for spin vectors.
* `kernelWeight`, `smoothObjective`, `smoothEstimates`: the kernel weights on the grid, the
  objective of *smooth* and its set of minimizers.
* `tvObjective`, `tvEstimates`: the objective of *TV* and its set of minimizers.
* `andGraph`, `orGraph`: the AND and OR combinations of node-wise estimates.

## Main statements

* `isingLaw_div_marginal`: for all couplings, every configuration $x$ and every node $u$, the
  conditional probability that the spin at $u$ is $x_u$ given the other spins of $x$ is
  $e^s / (e^s + e^{-s}) = \sigma(2 s)$ with $s = x_u \langle \theta_u, x_{\setminus u} \rangle$
  and $\sigma$ the logistic function.
* `log_isingLaw_div_marginal`: for all couplings, configurations and nodes, the logarithm of that
  conditional probability is $\gamma(\theta_u; x)$.
* `couplingGraph_adj_iff`: for distinct nodes $u$, $v$ and every configuration, $\theta_{uv} \ne 0$
  if and only if reversing the spin at $v$ changes the conditional probability of the spin at $u$.
* `smoothObjective_eq_logLoss`, `tvObjective_eq_logLoss`: for observations in $\{-1, 1\}^V$, the
  objectives are the weighted, and the unweighted, sums of the logistic log-losses of the labels
  $x_u$ at the scores $2 \langle \theta_u, x_{\setminus u} \rangle$, plus the penalties.
* `convexOn_smoothObjective`: for real observations, a nonnegative kernel, any bandwidth and time,
  and $\lambda_1 \ge 0$, the objective of *smooth* is convex.
* `convexOn_tvObjective`: for real observations, $\lambda_1 \ge 0$ and
  $\lambda_{\mathrm{TV}} \ge 0$, the objective of *TV* is convex.

## Implementation notes

The objectives accept any real observations; the source's are in $\{-1, 1\}^V$. Only at spin
vectors is `condLogLik` a conditional log-likelihood (`log_isingLaw_div_marginal` evaluates it at
the spin vector of a configuration); at other real vectors it is the algebraic extension of the
same expression. The grid point $t_i = (i + 1)/n$ has index `i : Fin n`. Equation (10) of the
source writes the data term of *TV* as $\sum_t \gamma(\theta^t_u; x^t)$; here it enters with a
minus sign, as in the weighted log-likelihood (8) of *smooth*. The estimates are sets of
minimizers: nothing here asserts that a minimizer exists or is unique. Conditional probabilities
are ratios of marginals in the sense of `MetaMathlibExt.FiniteWeight.marginal`, as in
`MarkovRandomField.lean`, which treats the Markov properties of weights that factorize over a
graph.

## References

* [M. Kolar, L. Song, A. Ahmed and E. P. Xing,
  *Estimating time-varying networks*][kolar2010timevarying]
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels.TimeVaryingIsing

open Finset Real MetaMathlibExt.FiniteWeight
open MathlibExt.Probability.SherringtonKirkpatrick (spin)
open Cslib.MachineLearning.LogisticRegression (logLoss)

variable {V : Type*} [Fintype V] [DecidableEq V]

-- The product `x_a x_c` of the spins of a configuration `x` at the two nodes of a pair `e`.
local notation "spinProd " x:max e:max =>
  Sym2.lift (Subtype.mk (fun a c => spin (x a) * spin (x c)) fun _ _ => mul_comm _ _) e

/-! ## The model -/

/-- **Pairwise Ising law.** Let $V$ be a finite set of nodes and let $\theta$ assign a real
coupling $\theta_{uv} = \theta_{vu}$ to each unordered pair $\{u, v\}$ of distinct nodes. A
configuration $x \in \{-1, 1\}^V$ is a Boolean vector, the value true at $v$ standing for
$x_v = 1$ and false for $x_v = -1$. The Ising law gives $x$ the probability

$$P_\theta(x) = \frac{1}{Z(\theta)} \exp\Big(\sum_{\{u, v\}} \theta_{uv} x_u x_v\Big),$$

where the sum runs over the unordered pairs of distinct nodes and $Z(\theta)$ is the sum of the
same exponential over all configurations.

Source: [M. Kolar, L. Song, A. Ahmed and E. P. Xing, *Estimating time-varying networks*
(§2, (1), p. 6)][kolar2010timevarying], with $V = \{1, \dots, p\}$; the sum there runs over the
edges, the pairs with $\theta_{uv} \ne 0$. -/
noncomputable def isingLaw (θ : {e : Sym2 V // ¬e.IsDiag} → ℝ) (x : V → Bool) : ℝ :=
  softmax (fun y : V → Bool => ∑ e, θ e * spinProd y e.1) x

/-- **Law of independent observations of a time-varying Ising model.** Let $V$ be a finite set of
nodes and, for each time $t \in \mathbb R$, let $\theta^t$ assign a real coupling
$\theta^t_{uv} = \theta^t_{vu}$ to each unordered pair $\{u, v\}$ of distinct nodes. Observations
$x^{t_0}, \dots, x^{t_{n - 1}} \in \{-1, 1\}^V$, each a Boolean vector with true standing for the
spin $1$ and false for $-1$, are taken at the points $t_i = (i + 1)/n$ with $0 \le i < n$ (the
grid $\{1/n, 2/n, \dots, 1\}$, with no points when $n = 0$), one at each point and independently,
$x^{t_i}$ following the Ising law $P_{\theta^{t_i}}$. Their joint probability is

$$\prod_{i = 0}^{n - 1} P_{\theta^{t_i}}(x^{t_i}), \qquad
P_\theta(x) = \frac{1}{Z(\theta)} \exp\Big(\sum_{\{u, v\}} \theta_{uv} x_u x_v\Big),$$

where the sum runs over the unordered pairs of distinct nodes and $Z(\theta)$ is the sum of the
same exponential over all configurations.

Source: introduced here, for the independent sample of [M. Kolar, L. Song, A. Ahmed and
E. P. Xing, *Estimating time-varying networks* (§2, p. 6)][kolar2010timevarying], which is
defined there for $V = \{1, \dots, p\}$. -/
noncomputable def sampleLaw (θ : ℝ → {e : Sym2 V // ¬e.IsDiag} → ℝ) {n : ℕ}
    (x : Fin n → V → Bool) : ℝ :=
  ∏ i : Fin n, isingLaw (θ (((i : ℕ) + 1 : ℝ) / n)) (x i)

/-- **Couplings of a node of a pairwise Ising model.** Let $V$ be a finite set of nodes and let
$\theta$ assign a real coupling $\theta_{uv} = \theta_{vu}$ to each unordered pair $\{u, v\}$ of
distinct nodes. The couplings of a node $u$ form the vector $\theta_u = (\theta_{uv})_{v \ne u}$,
indexed by the nodes other than $u$.

Source: [M. Kolar, L. Song, A. Ahmed and E. P. Xing, *Estimating time-varying networks*
(§2, p. 6)][kolar2010timevarying], with $V = \{1, \dots, p\}$. -/
def nodeCouplings (θ : {e : Sym2 V // ¬e.IsDiag} → ℝ) (u : V) : {v // v ≠ u} → ℝ :=
  fun v => θ ⟨s(u, v), fun h => v.2 (Sym2.mk_isDiag_iff.1 h).symm⟩

/-- **Graph of the nonzero couplings of a pairwise Ising model.** Let $V$ be a finite set of nodes
and let $\theta$ assign a real coupling $\theta_{uv} = \theta_{vu}$ to each unordered pair
$\{u, v\}$ of distinct nodes. The graph of $\theta$ on $V$ joins distinct nodes $u$ and $v$ exactly
when $\theta_{uv} \ne 0$, so the neighbours of $u$ form the set
$S(u) = \{v \ne u : \theta_{uv} \ne 0\}$.

Source: [M. Kolar, L. Song, A. Ahmed and E. P. Xing, *Estimating time-varying networks*
(§2, p. 6)][kolar2010timevarying], with $V = \{1, \dots, p\}$, where $S(u)$ is written as the set
of edges $(u, v)$ with $\theta_{uv} \ne 0$. -/
def couplingGraph (θ : {e : Sym2 V // ¬e.IsDiag} → ℝ) : SimpleGraph V where
  Adj u v := ∃ h : v ≠ u, nodeCouplings θ u ⟨v, h⟩ ≠ 0
  symm := ⟨fun _ _ ⟨h, hθ⟩ => ⟨h.symm, by simpa only [nodeCouplings, Sym2.eq_swap] using hθ⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Conditional log-likelihood of a node of a pairwise Ising model, extended to real vectors.**
Let $V$ be a finite set of nodes, $u \in V$, let $\theta_u = (\theta_{uv})_{v \ne u}$ be real
couplings of $u$ and let $x \in \mathbb R^V$. Writing
$\langle \theta_u, x_{\setminus u} \rangle = \sum_{v \ne u} \theta_{uv} x_v$, the value is

$$\gamma(\theta_u; x) = x_u \langle \theta_u, x_{\setminus u} \rangle - \log\big(e^{\langle
\theta_u, x_{\setminus u} \rangle} + e^{-\langle \theta_u, x_{\setminus u} \rangle}\big).$$

On spin vectors $x \in \{-1, 1\}^V$ this is the conditional log-likelihood of the spin at $u$: the
logarithm of the conditional probability that the spin at $u$ is $x_u$ given the other spins of
$x$, under a pairwise Ising law whose couplings at $u$ are $\theta_u$. On other real vectors it is
the algebraic extension of the same expression.

Source: introduced here, for the conditional log-likelihood of [M. Kolar, L. Song, A. Ahmed and
E. P. Xing, *Estimating time-varying networks* (§2, (6), p. 7)][kolar2010timevarying], which is
defined there for $x \in \{-1, 1\}^V$. -/
noncomputable def condLogLik (u : V) (θu : {v // v ≠ u} → ℝ) (x : V → ℝ) : ℝ :=
  x u * ∑ v, θu v * x v - log (exp (∑ v, θu v * x v) + exp (-∑ v, θu v * x v))

/-! ## The two estimators -/

/-- **Kernel weights on the grid of observation times.** For $n$ observations, the grid is
$\mathcal T_n = \{1/n, 2/n, \dots, 1\}$, its $i$-th point being $t_i = (i + 1)/n$ for
$0 \le i < n$; it has no points when $n = 0$. For a kernel $K : \mathbb R \to \mathbb R$, a
bandwidth $h$ and a time $\tau$, write $K_h(s) = K(s/h)$. The weight of the $i$-th point is

$$w^\tau_i = \frac{K_h(t_i - \tau)}{\sum_{j = 0}^{n - 1} K_h(t_j - \tau)},$$

with division by zero read as zero: $K_0$ is the constant $K(0)$, and every weight is zero when the
denominator is zero.

Source: introduced here, for the weights of [M. Kolar, L. Song, A. Ahmed and E. P. Xing,
*Estimating time-varying networks* (§2, p. 6; §2.1, p. 9)][kolar2010timevarying], which are
defined there for a symmetric, nonnegative kernel. -/
noncomputable def kernelWeight (K : ℝ → ℝ) (h τ : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  K ((((i : ℕ) + 1 : ℝ) / n - τ) / h) / ∑ j : Fin n, K ((((j : ℕ) + 1 : ℝ) / n - τ) / h)

/-- **Objective of kernel-smoothed neighbourhood selection.** Let $V$ be a finite set of nodes,
$u \in V$, and let $x^{t_0}, \dots, x^{t_{n - 1}} \in \mathbb R^V$ be observations at the points
$t_i = (i + 1)/n$, $0 \le i < n$, of the grid $\{1/n, 2/n, \dots, 1\}$ (none when $n = 0$). For
a kernel $K : \mathbb R \to \mathbb R$, a bandwidth $h$, a time $\tau$ and a penalty parameter
$\lambda_1$, the objective at couplings $\theta_u = (\theta_{uv})_{v \ne u}$ of $u$ is

$$-\sum_{i = 0}^{n - 1} w^\tau_i \, \gamma(\theta_u; x^{t_i}) + \lambda_1 \sum_{v \ne u}
|\theta_{uv}|.$$

Here $w^\tau_i = K((t_i - \tau)/h) / \sum_j K((t_j - \tau)/h)$, with division by zero read as
zero, and $\gamma(\theta_u; x) = x_u \langle \theta_u, x_{\setminus u} \rangle -
\log(e^{\langle \theta_u, x_{\setminus u} \rangle} + e^{-\langle \theta_u, x_{\setminus u}
\rangle})$ with $\langle \theta_u, x_{\setminus u} \rangle = \sum_{v \ne u} \theta_{uv} x_v$.

Source: introduced here, for the objective (7)–(8) of [M. Kolar, L. Song, A. Ahmed and
E. P. Xing, *Estimating time-varying networks* (§2.1, p. 9)][kolar2010timevarying], which is
defined there for $\tau \in [0, 1]$, observations in $\{-1, 1\}^V$, a symmetric nonnegative kernel
and $\lambda_1 \ge 0$. -/
noncomputable def smoothObjective (K : ℝ → ℝ) (h τ lam₁ : ℝ) {n : ℕ} (x : Fin n → V → ℝ)
    (u : V) (θu : {v // v ≠ u} → ℝ) : ℝ :=
  -∑ i, kernelWeight K h τ n i * condLogLik u θu (x i) + lam₁ * ∑ v, |θu v|

/-- **Kernel-smoothed neighbourhood selection estimates.** Let $V$ be a finite set of nodes,
$u \in V$, and let $x^{t_0}, \dots, x^{t_{n - 1}} \in \mathbb R^V$ be observations at the points
$t_i = (i + 1)/n$, $0 \le i < n$, of the grid $\{1/n, 2/n, \dots, 1\}$ (none when $n = 0$). For
a kernel $K : \mathbb R \to \mathbb R$, a bandwidth $h$, a time $\tau$ and a penalty parameter
$\lambda_1$, the estimates of the couplings of $u$ at $\tau$ are the minimizers
$\hat\theta^\tau_u$, over all couplings $\theta_u = (\theta_{uv})_{v \ne u}$ of $u$, of

$$-\sum_{i = 0}^{n - 1} w^\tau_i \, \gamma(\theta_u; x^{t_i}) + \lambda_1 \sum_{v \ne u}
|\theta_{uv}|.$$

Here $w^\tau_i = K((t_i - \tau)/h) / \sum_j K((t_j - \tau)/h)$, with division by zero read as
zero, and $\gamma(\theta_u; x) = x_u \langle \theta_u, x_{\setminus u} \rangle -
\log(e^{\langle \theta_u, x_{\setminus u} \rangle} + e^{-\langle \theta_u, x_{\setminus u}
\rangle})$ with $\langle \theta_u, x_{\setminus u} \rangle = \sum_{v \ne u} \theta_{uv} x_v$.

Source: introduced here, for the estimator (7) of [M. Kolar, L. Song, A. Ahmed and E. P. Xing,
*Estimating time-varying networks* (§2.1, p. 9)][kolar2010timevarying], which is defined there for
$\tau \in [0, 1]$, observations in $\{-1, 1\}^V$, a symmetric nonnegative kernel and
$\lambda_1 \ge 0$. -/
def smoothEstimates (K : ℝ → ℝ) (h τ lam₁ : ℝ) {n : ℕ} (x : Fin n → V → ℝ) (u : V) :
    Set ({v // v ≠ u} → ℝ) :=
  {θu | IsMinOn (smoothObjective K h τ lam₁ x u) Set.univ θu}

/-- **Objective of total-variation neighbourhood selection.** Let $V$ be a finite set of nodes,
$u \in V$, and let $x^{t_0}, \dots, x^{t_{n - 1}} \in \mathbb R^V$ be observations at the points
$t_i = (i + 1)/n$, $0 \le i < n$, of the grid $\{1/n, 2/n, \dots, 1\}$ (none when $n = 0$). For
penalty parameters $\lambda_1$ and $\lambda_{\mathrm{TV}}$, the objective at a family of couplings
$\theta^{t_i}_u = (\theta^{t_i}_{uv})_{v \ne u}$ of $u$, one for each grid point, is

$$-\sum_{i = 0}^{n - 1} \gamma(\theta^{t_i}_u; x^{t_i}) + \lambda_1 \sum_{i = 0}^{n - 1}
\sum_{v \ne u} |\theta^{t_i}_{uv}| + \lambda_{\mathrm{TV}} \sum_{v \ne u} \sum_{i = 1}^{n - 1}
\big|\theta^{t_i}_{uv} - \theta^{t_{i - 1}}_{uv}\big|.$$

Here $\gamma(\theta_u; x) = x_u \langle \theta_u, x_{\setminus u} \rangle -
\log(e^{\langle \theta_u, x_{\setminus u} \rangle} + e^{-\langle \theta_u, x_{\setminus u}
\rangle})$ with $\langle \theta_u, x_{\setminus u} \rangle = \sum_{v \ne u} \theta_{uv} x_v$.

Source: introduced here, for the objective (10) of [M. Kolar, L. Song, A. Ahmed and E. P. Xing,
*Estimating time-varying networks* (§2.2, p. 10)][kolar2010timevarying], which is defined there
for observations in $\{-1, 1\}^V$ and writes its first sum as $\sum_t \gamma(\theta^t_u; x^t)$;
here that sum enters with a minus sign, as on the ATLAS roadmap page
*Kernel-smoothed and total-variation neighbourhood selection for time-varying Ising networks*
and as the conditional log-likelihood does in the weighted log-likelihood (8) of §2.1 (p. 9). -/
noncomputable def tvObjective (lam₁ lamTV : ℝ) {n : ℕ} (x : Fin n → V → ℝ) (u : V)
    (Θ : Fin n → {v // v ≠ u} → ℝ) : ℝ :=
  -∑ i, condLogLik u (Θ i) (x i) + lam₁ * ∑ i, ∑ v, |Θ i v| +
    lamTV * ∑ v, ∑ i : Fin (n - 1),
      |Θ ⟨i + 1, by have := i.isLt; omega⟩ v - Θ ⟨i, by have := i.isLt; omega⟩ v|

/-- **Total-variation neighbourhood selection estimates.** Let $V$ be a finite set of nodes,
$u \in V$, and let $x^{t_0}, \dots, x^{t_{n - 1}} \in \mathbb R^V$ be observations at the points
$t_i = (i + 1)/n$, $0 \le i < n$, of the grid $\{1/n, 2/n, \dots, 1\}$ (none when $n = 0$). For
penalty parameters $\lambda_1$ and $\lambda_{\mathrm{TV}}$, the estimates are the minimizers
$(\hat\theta^{t_i}_u)_{i < n}$, over all families of couplings
$\theta^{t_i}_u = (\theta^{t_i}_{uv})_{v \ne u}$ of $u$, one for each grid point, of

$$-\sum_{i = 0}^{n - 1} \gamma(\theta^{t_i}_u; x^{t_i}) + \lambda_1 \sum_{i = 0}^{n - 1}
\sum_{v \ne u} |\theta^{t_i}_{uv}| + \lambda_{\mathrm{TV}} \sum_{v \ne u} \sum_{i = 1}^{n - 1}
\big|\theta^{t_i}_{uv} - \theta^{t_{i - 1}}_{uv}\big|.$$

Here $\gamma(\theta_u; x) = x_u \langle \theta_u, x_{\setminus u} \rangle -
\log(e^{\langle \theta_u, x_{\setminus u} \rangle} + e^{-\langle \theta_u, x_{\setminus u}
\rangle})$ with $\langle \theta_u, x_{\setminus u} \rangle = \sum_{v \ne u} \theta_{uv} x_v$.

Source: introduced here, for the estimator (10) of [M. Kolar, L. Song, A. Ahmed and E. P. Xing,
*Estimating time-varying networks* (§2.2, p. 10)][kolar2010timevarying], which is defined there
for observations in $\{-1, 1\}^V$ and writes its first sum as $\sum_t \gamma(\theta^t_u; x^t)$;
here that sum enters with a minus sign, as on the ATLAS roadmap page
*Kernel-smoothed and total-variation neighbourhood selection for time-varying Ising networks*
and as the conditional log-likelihood does in the weighted log-likelihood (8) of §2.1 (p. 9). -/
def tvEstimates (lam₁ lamTV : ℝ) {n : ℕ} (x : Fin n → V → ℝ) (u : V) :
    Set (Fin n → {v // v ≠ u} → ℝ) :=
  {Θ | IsMinOn (tvObjective lam₁ lamTV x u) Set.univ Θ}

/-- **AND combination of node-wise neighbourhood estimates.** Let $V$ be a finite set of nodes
and, for each node $u$, let $\hat\theta_u = (\hat\theta_{uv})_{v \ne u}$ be real estimated
couplings of $u$, with estimated neighbourhood $\hat S(u) = \{v \ne u : \hat\theta_{uv} \ne 0\}$.
The AND graph joins distinct nodes $u$ and $v$ when $v \in \hat S(u)$ and $u \in \hat S(v)$, that
is, when $\hat\theta_{uv} \ne 0$ and $\hat\theta_{vu} \ne 0$.

Source: introduced here, for the min symmetrization (3) of [M. Kolar, L. Song, A. Ahmed and
E. P. Xing, *Estimating time-varying networks* (§2, p. 7)][kolar2010timevarying], under which an
edge $(u, v)$ enters the estimated graph only if it lies in both $\hat S(u)$ and $\hat S(v)$. -/
def andGraph (θhat : ∀ u : V, {v // v ≠ u} → ℝ) : SimpleGraph V where
  Adj u v := ∃ h : v ≠ u, θhat u ⟨v, h⟩ ≠ 0 ∧ θhat v ⟨u, h.symm⟩ ≠ 0
  symm := ⟨fun _ _ ⟨h, h₁, h₂⟩ => ⟨h.symm, h₂, h₁⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **OR combination of node-wise neighbourhood estimates.** Let $V$ be a finite set of nodes
and, for each node $u$, let $\hat\theta_u = (\hat\theta_{uv})_{v \ne u}$ be real estimated
couplings of $u$, with estimated neighbourhood $\hat S(u) = \{v \ne u : \hat\theta_{uv} \ne 0\}$.
The OR graph joins distinct nodes $u$ and $v$ when $v \in \hat S(u)$ or $u \in \hat S(v)$, that
is, when $\hat\theta_{uv} \ne 0$ or $\hat\theta_{vu} \ne 0$.

Source: introduced here, for the max symmetrization (4) of [M. Kolar, L. Song, A. Ahmed and
E. P. Xing, *Estimating time-varying networks* (§2, p. 7)][kolar2010timevarying], under which an
edge $(u, v)$ enters the estimated graph if it lies in at least one of $\hat S(u)$ and
$\hat S(v)$. -/
def orGraph (θhat : ∀ u : V, {v // v ≠ u} → ℝ) : SimpleGraph V where
  Adj u v := ∃ h : v ≠ u, θhat u ⟨v, h⟩ ≠ 0 ∨ θhat v ⟨u, h.symm⟩ ≠ 0
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ## The conditional law of a node -/

-- Changing the spin at `u` to that of `b` changes only the terms of the exponent through `u`,
-- which add up to the spin of `b` times `∑ v, θ_uv x_v`.
private theorem exponent_update (θ : {e : Sym2 V // ¬e.IsDiag} → ℝ) (x : V → Bool) (u : V)
    (b : Bool) :
    ∑ e, θ e * spinProd (Function.update x u b) e.1 =
      spin b * ∑ v, nodeCouplings θ u v * spin (x v) +
        ∑ e ∈ univ.filter (fun e : {e : Sym2 V // ¬e.IsDiag} => u ∉ e.1), θ e * spinProd x e.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun e : {e : Sym2 V // ¬e.IsDiag} => u ∈ e.1)]
  congr 1
  · -- the pairs through `u` are the pairs `s(u, v)` with `v ≠ u`
    rw [Finset.mul_sum]
    refine Finset.sum_bij'
      (fun e he => ⟨Sym2.Mem.other (mem_filter.1 he).2, Sym2.other_ne e.2 _⟩)
      (fun v _ => ⟨s(u, v), fun h => v.2 (Sym2.mk_isDiag_iff.1 h).symm⟩)
      (fun _ _ => mem_univ _) (fun v _ => mem_filter.2 ⟨mem_univ _, Sym2.mem_mk_left _ _⟩)
      (fun e he => Subtype.ext (Sym2.other_spec (mem_filter.1 he).2))
      (fun v _ => Subtype.ext (Sym2.congr_right.1 (Sym2.other_spec (Sym2.mem_mk_left u v.1))))
      (fun e he => ?_)
    obtain ⟨e, hd⟩ := e
    have hu : u ∈ e := (mem_filter.1 he).2
    have hne : Sym2.Mem.other hu ≠ u := Sym2.other_ne hd hu
    have hpair : spinProd (Function.update x u b) e =
        spinProd (Function.update x u b) s(u, Sym2.Mem.other hu) := by
      rw [Sym2.other_spec hu]
    have hθ : nodeCouplings θ u ⟨Sym2.Mem.other hu, hne⟩ = θ ⟨e, hd⟩ :=
      congrArg θ (Subtype.ext (Sym2.other_spec hu))
    rw [hθ, hpair, Sym2.lift_mk]
    simp only [Function.update_self, Function.update_of_ne hne]
    ring
  · refine Finset.sum_congr rfl fun e he => ?_
    have hu : u ∉ e.1 := (mem_filter.1 he).2
    congr 1
    revert hu
    induction e.1 with
    | mk a c =>
      intro hu
      have ha : a ≠ u := fun h => hu (h ▸ Sym2.mem_mk_left a c)
      have hc : c ≠ u := fun h => hu (h ▸ Sym2.mem_mk_right a c)
      simp only [Sym2.lift_mk, Function.update_of_ne ha, Function.update_of_ne hc]

-- The configurations that agree with `x` off `u` are its two updates at `u`.
private theorem marginal_compl_singleton_eq_add (p : (V → Bool) → ℝ) (x : V → Bool)
    (u : V) :
    marginal p {u}ᶜ x = p (Function.update x u true) + p (Function.update x u false) := by
  unfold marginal
  rw [← Fintype.sum_bool (fun b => p (Function.update x u b))]
  refine Finset.sum_nbij' (fun y => y u) (fun b => Function.update x u b)
    (fun _ _ => mem_univ _) (fun b _ => ?_) (fun y hy => ?_) (fun b _ => by simp)
    (fun y hy => ?_)
  · simp only [mem_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun v hv => Function.update_of_ne hv _ _
  · simp only [mem_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_singleton_iff] at hy
    funext v
    by_cases hv : v = u
    · subst hv
      simp
    · simp [Function.update_of_ne hv, hy v hv]
  · simp only [mem_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_singleton_iff] at hy
    congr 1
    funext v
    by_cases hv : v = u
    · subst hv
      simp
    · simp [Function.update_of_ne hv, hy v hv]

/-- **The conditional law of a node is logistic.** Let $V$ be a finite set of nodes, let $\theta$
assign a real coupling $\theta_{uv} = \theta_{vu}$ to each unordered pair of distinct nodes, and
let $P_\theta(x) = Z(\theta)^{-1} \exp(\sum_{\{u, v\}} \theta_{uv} x_u x_v)$ be the Ising law on
$\{-1, 1\}^V$, the sum running over the unordered pairs of distinct nodes and $Z(\theta)$ being
the sum of the same exponential over all configurations, each a Boolean vector with true standing
for the spin $1$ and false for $-1$. Let $x$ be a configuration and $u$ a node, and write
$s = x_u \sum_{v \ne u} \theta_{uv} x_v$. The conditional probability under $P_\theta$ that the
spin at $u$ is $x_u$ given that every other spin is that of $x$, namely $P_\theta(x)$ divided by
the total probability of the configurations that agree with $x$ at every node other than $u$, is

$$\frac{e^{s}}{e^{s} + e^{-s}} = \sigma(2 s),$$

where $\sigma(z) = 1/(1 + e^{-z})$ is the logistic function.

Source: [M. Kolar, L. Song, A. Ahmed and E. P. Xing, *Estimating time-varying networks*
(§2, (5), p. 7)][kolar2010timevarying], which gives the first expression; the source does not
prove it, and the proof is derived here, as is the form $\sigma(2 s)$. -/
theorem isingLaw_div_marginal (θ : {e : Sym2 V // ¬e.IsDiag} → ℝ) (x : V → Bool) (u : V) :
    isingLaw θ x / marginal (isingLaw θ) {u}ᶜ x =
        exp (spin (x u) * ∑ v, nodeCouplings θ u v * spin (x v)) /
          (exp (spin (x u) * ∑ v, nodeCouplings θ u v * spin (x v)) +
            exp (-(spin (x u) * ∑ v, nodeCouplings θ u v * spin (x v)))) ∧
      isingLaw θ x / marginal (isingLaw θ) {u}ᶜ x =
        sigmoid (2 * (spin (x u) * ∑ v, nodeCouplings θ u v * spin (x v))) := by
  set L := ∑ v, nodeCouplings θ u v * spin (x v)
  set C := ∑ e ∈ univ.filter (fun e : {e : Sym2 V // ¬e.IsDiag} => u ∉ e.1), θ e * spinProd x e.1
  have hE : ∀ b : Bool, ∑ e, θ e * spinProd (Function.update x u b) e.1 = spin b * L + C :=
    exponent_update θ x u
  have hEx : ∑ e, θ e * spinProd x e.1 = spin (x u) * L + C := by
    simpa only [Function.update_eq_self] using hE (x u)
  have htrue : spin true = 1 := by simp [spin]
  have hfalse : spin false = -1 := by simp [spin]
  have hZ : 0 < ∑ y : V → Bool, exp (∑ e, θ e * spinProd y e.1) := sum_exp_pos _
  have h5 : exp (spin (x u) * L) / (exp (spin (x u) * L) + exp (-(spin (x u) * L))) =
      sigmoid (2 * (spin (x u) * L)) := by
    rw [← sigmoid_log_sub_log (exp_pos _) (exp_pos _), log_exp, log_exp]
    ring_nf
  have hratio : isingLaw θ x / marginal (isingLaw θ) {u}ᶜ x = sigmoid (2 * (spin (x u) * L)) := by
    rw [marginal_compl_singleton_eq_add]
    simp only [isingLaw, softmax]
    rw [← add_div, div_div_div_cancel_right₀ hZ.ne', hEx, hE true, hE false, htrue, hfalse]
    cases hxu : x u
    · rw [hfalse, add_comm (exp (1 * L + C)), ← sigmoid_log_sub_log (exp_pos _) (exp_pos _),
        log_exp, log_exp]
      ring_nf
    · rw [htrue, ← sigmoid_log_sub_log (exp_pos _) (exp_pos _), log_exp, log_exp]
      ring_nf
  exact ⟨hratio.trans h5.symm, hratio⟩

/-- **The conditional log-likelihood is the log of the conditional law.** Let $V$ be a finite set
of nodes, let $\theta$ assign a real coupling $\theta_{uv} = \theta_{vu}$ to each unordered pair
of distinct nodes, and let $P_\theta(x) = Z(\theta)^{-1} \exp(\sum_{\{u, v\}} \theta_{uv} x_u
x_v)$ be the Ising law on $\{-1, 1\}^V$, the sum running over the unordered pairs of distinct
nodes and $Z(\theta)$ being the sum of the same exponential over all configurations, each a Boolean
vector with true standing for the spin $1$ and false for $-1$. Let $x$ be a configuration and $u$
a node. The logarithm of the conditional probability under $P_\theta$ that the spin at $u$ is
$x_u$ given that every other spin is that of $x$, namely $P_\theta(x)$ divided by the total
probability of the configurations that agree with $x$ at every node other than $u$, is

$$\gamma(\theta_u; x) = x_u \langle \theta_u, x_{\setminus u} \rangle - \log\big(e^{\langle
\theta_u, x_{\setminus u} \rangle} + e^{-\langle \theta_u, x_{\setminus u} \rangle}\big),$$

where $\theta_u = (\theta_{uv})_{v \ne u}$ and $\langle \theta_u, x_{\setminus u} \rangle =
\sum_{v \ne u} \theta_{uv} x_v$.

Source: [M. Kolar, L. Song, A. Ahmed and E. P. Xing, *Estimating time-varying networks*
(§2, (6), p. 7)][kolar2010timevarying]; the source does not prove it, and the proof is derived
here. -/
theorem log_isingLaw_div_marginal (θ : {e : Sym2 V // ¬e.IsDiag} → ℝ) (x : V → Bool)
    (u : V) :
    log (isingLaw θ x / marginal (isingLaw θ) {u}ᶜ x) =
      condLogLik u (nodeCouplings θ u) fun v => spin (x v) := by
  rw [(isingLaw_div_marginal θ x u).1, condLogLik]
  set L := ∑ v, nodeCouplings θ u v * spin (x v)
  have hpos : 0 < exp (spin (x u) * L) + exp (-(spin (x u) * L)) := by positivity
  rw [log_div (exp_pos _).ne' hpos.ne', log_exp]
  congr 2
  cases x u <;> simp [spin, add_comm]

/-- **The neighbourhood of a node is read off from its conditional law.** Let $V$ be a finite set
of nodes, let $\theta$ assign a real coupling $\theta_{uv} = \theta_{vu}$ to each unordered pair of
distinct nodes, and let $P_\theta(x) = Z(\theta)^{-1} \exp(\sum_{\{u, v\}} \theta_{uv} x_u x_v)$
be the Ising law on $\{-1, 1\}^V$, the sum running over the unordered pairs of distinct nodes and
$Z(\theta)$ being the sum of the same exponential over all configurations, each a Boolean vector
with true standing for the spin $1$ and false for $-1$. Let $u \ne v$ be nodes, let $x$ be a
configuration and let $x'$ be $x$ with the spin at $v$ reversed. Then $\theta_{uv} \ne 0$, that is,
$v$ is a neighbour of $u$ in the graph of $\theta$, if and only if the conditional probability
under $P_\theta$ that the spin at $u$ is $x_u$ given that every other spin is that of $x$ differs
from the conditional probability that the spin at $u$ is $x_u$ given that every other spin is
that of $x'$. Each conditional probability is the probability of the configuration divided by the
total probability of the configurations that agree with it at every node other than $u$.

Source: the ATLAS roadmap page
*Kernel-smoothed and total-variation neighbourhood selection for time-varying Ising networks*,
which says that the neighbourhood of $u$ is read off from the conditional law of the spin at $u$
given the others. The criterion above and its proof are derived here from [M. Kolar, L. Song,
A. Ahmed and E. P. Xing, *Estimating time-varying networks*
(§2, (5), pp. 6–7)][kolar2010timevarying], where the neighbourhood of $u$ is the nonzero pattern of
the couplings $\theta_u$, the coefficients of the conditional law (5). -/
theorem couplingGraph_adj_iff (θ : {e : Sym2 V // ¬e.IsDiag} → ℝ) {u v : V} (hvu : v ≠ u)
    (x : V → Bool) :
    (couplingGraph θ).Adj u v ↔
      isingLaw θ (Function.update x v (!x v)) /
          marginal (isingLaw θ) {u}ᶜ (Function.update x v (!x v)) ≠
        isingLaw θ x / marginal (isingLaw θ) {u}ᶜ x := by
  rw [(isingLaw_div_marginal θ _ u).2, (isingLaw_div_marginal θ x u).2,
    Function.update_of_ne hvu.symm, Ne, sigmoid_inj]
  have hpt : ∀ w : {w // w ≠ u}, spin (Function.update x v (!x v) w.1) =
      spin (x w) + if w = ⟨v, hvu⟩ then -2 * spin (x v) else 0 := by
    intro w
    by_cases hw : w = ⟨v, hvu⟩
    · subst hw
      cases x v <;> norm_num [spin]
    · have hwv : w.1 ≠ v := fun h => hw (Subtype.ext h)
      simp [Function.update_of_ne hwv, hw]
  have hsum : ∑ w, nodeCouplings θ u w * spin (Function.update x v (!x v) w.1) =
      ∑ w, nodeCouplings θ u w * spin (x w) - 2 * nodeCouplings θ u ⟨v, hvu⟩ * spin (x v) := by
    simp only [hpt, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have hsx : ∀ b : Bool, spin b ≠ 0 := fun b => by cases b <;> norm_num [spin]
  rw [hsum]
  constructor
  · rintro ⟨_, h⟩ heq
    apply h
    have h2 : 2 * (2 * (spin (x u) * (nodeCouplings θ u ⟨v, hvu⟩ * spin (x v)))) = 0 := by
      linear_combination -heq
    simpa [hsx] using h2
  · intro hne
    refine ⟨hvu, fun h0 => hne ?_⟩
    rw [h0]
    ring

-- At a spin vector, `-γ(θ_u; x)` is the log-loss of the label `x_u` at the score
-- `2 ∑ v, θ_uv x_v`.
private theorem neg_condLogLik_spin (u : V) (θu : {v // v ≠ u} → ℝ) (x : V → Bool) :
    -condLogLik u θu (fun v => spin (x v)) = logLoss (x u) (2 * ∑ v, θu v * spin (x v)) := by
  simp only [condLogLik, logLoss, Cslib.MachineLearning.LogisticRegression.ind]
  set L := ∑ v, θu v * spin (x v)
  have hsplit : exp L + exp (-L) = exp (-L) * (1 + exp (2 * L)) := by
    rw [mul_add, mul_one, ← exp_add]
    ring_nf
  rw [softplus, hsplit, log_mul (exp_pos _).ne' (by positivity), log_exp]
  have htrue : spin true = 1 := by simp [spin]
  have hfalse : spin false = -1 := by simp [spin]
  cases x u
  · rw [hfalse]
    simp only [Bool.false_eq_true, ite_false]
    ring
  · rw [htrue]
    simp only [ite_true]
    ring

/-- **Kernel-smoothed selection is a weighted $\ell_1$-penalized logistic regression.** Let $V$ be
a finite set of nodes, $u \in V$, and let $x^{t_0}, \dots, x^{t_{n - 1}} \in \{-1, 1\}^V$ be
observations, each a Boolean vector with true standing for the spin $1$ and false for $-1$, at the
points $t_i = (i + 1)/n$ with $0 \le i < n$. For a kernel $K : \mathbb R \to \mathbb R$, a
bandwidth $h$, a time $\tau$ and a penalty parameter $\lambda_1$, the objective of *smooth*,
$-\sum_i w^\tau_i \, \gamma(\theta_u; x^{t_i}) + \lambda_1 \sum_{v \ne u} |\theta_{uv}|$, equals

$$\sum_{i = 0}^{n - 1} w^\tau_i \, \ell\Big(y_i, \, 2 \sum_{v \ne u} \theta_{uv} x^{t_i}_v\Big) +
\lambda_1 \sum_{v \ne u} |\theta_{uv}|$$

at all couplings $\theta_u = (\theta_{uv})_{v \ne u}$ of $u$, where $y_i = 1$ if $x^{t_i}_u = 1$
and $y_i = 0$ otherwise, and $\ell(y, z) = \log(1 + e^z) - y z$ is the logistic log-loss of the
label $y$ at the score $z$. Here $w^\tau_i = K((t_i - \tau)/h) / \sum_j K((t_j - \tau)/h)$, with
division by zero read as zero, and $\gamma(\theta_u; x) = x_u \langle \theta_u, x_{\setminus u}
\rangle - \log(e^{\langle \theta_u, x_{\setminus u} \rangle} + e^{-\langle \theta_u,
x_{\setminus u} \rangle})$ with $\langle \theta_u, x_{\setminus u} \rangle = \sum_{v \ne u}
\theta_{uv} x_v$.

Source: [M. Kolar, L. Song, A. Ahmed and E. P. Xing, *Estimating time-varying networks*
(§2.1, p. 9)][kolar2010timevarying], which identifies (7) with the objective of $\ell_1$-penalized
logistic regression; the source does not prove it, and the proof is derived here. -/
theorem smoothObjective_eq_logLoss (K : ℝ → ℝ) (h τ lam₁ : ℝ) {n : ℕ} (x : Fin n → V → Bool)
    (u : V) (θu : {v // v ≠ u} → ℝ) :
    smoothObjective K h τ lam₁ (fun i v => spin (x i v)) u θu =
      ∑ i, kernelWeight K h τ n i * logLoss (x i u) (2 * ∑ v, θu v * spin (x i v)) +
        lam₁ * ∑ v, |θu v| := by
  simp only [smoothObjective, ← neg_condLogLik_spin, mul_neg, Finset.sum_neg_distrib]

/-- **Total-variation neighbourhood selection is a fused-lasso logistic regression.** Let $V$ be a
finite set of nodes, $u \in V$, and let $x^{t_0}, \dots, x^{t_{n - 1}} \in \{-1, 1\}^V$ be
observations, each a Boolean vector with true standing for the spin $1$ and false for $-1$, at
the points $t_i = (i + 1)/n$ with $0 \le i < n$. For penalty parameters $\lambda_1$ and
$\lambda_{\mathrm{TV}}$, the objective of *TV*,

$$-\sum_{i = 0}^{n - 1} \gamma(\theta^{t_i}_u; x^{t_i}) + \lambda_1 \sum_{i = 0}^{n - 1}
\sum_{v \ne u} |\theta^{t_i}_{uv}| + \lambda_{\mathrm{TV}} \sum_{v \ne u} \sum_{i = 1}^{n - 1}
\big|\theta^{t_i}_{uv} - \theta^{t_{i - 1}}_{uv}\big|,$$

equals the sum of logistic log-losses with the $\ell_1$ and total-variation penalties of the fused
lasso,

$$\sum_{i = 0}^{n - 1} \ell\Big(y_i, \, 2 \sum_{v \ne u} \theta^{t_i}_{uv} x^{t_i}_v\Big) +
\lambda_1 \sum_{i = 0}^{n - 1} \sum_{v \ne u} |\theta^{t_i}_{uv}| + \lambda_{\mathrm{TV}}
\sum_{v \ne u} \sum_{i = 1}^{n - 1} \big|\theta^{t_i}_{uv} - \theta^{t_{i - 1}}_{uv}\big|,$$

at every family of couplings $\theta^{t_i}_u = (\theta^{t_i}_{uv})_{v \ne u}$ of $u$, one for each
grid point. Here $y_i = 1$ if $x^{t_i}_u = 1$ and $y_i = 0$ otherwise,
$\ell(y, z) = \log(1 + e^z) - y z$ is the logistic log-loss of the label $y$ at the score $z$, and
$\gamma(\theta_u; x) = x_u \langle \theta_u, x_{\setminus u} \rangle - \log(e^{\langle \theta_u,
x_{\setminus u} \rangle} + e^{-\langle \theta_u, x_{\setminus u} \rangle})$ with
$\langle \theta_u, x_{\setminus u} \rangle = \sum_{v \ne u} \theta_{uv} x_v$.

Source: [M. Kolar, L. Song, A. Ahmed and E. P. Xing, *Estimating time-varying networks*
(§2.2, p. 10; §2.4, p. 13)][kolar2010timevarying], which names the penalty of (10) the fused lasso
penalty, writes the first sum of (10) as $\sum_t \gamma(\theta^t_u; x^t)$ and reads $\gamma$ as a
logistic regression loss; here that sum enters with a minus sign, as on the ATLAS roadmap page
*Kernel-smoothed and total-variation neighbourhood selection for time-varying Ising networks*
and as the conditional log-likelihood does in the weighted log-likelihood (8) of §2.1 (p. 9). The
source does not prove the identity, and the proof is derived here. -/
theorem tvObjective_eq_logLoss (lam₁ lamTV : ℝ) {n : ℕ} (x : Fin n → V → Bool) (u : V)
    (Θ : Fin n → {v // v ≠ u} → ℝ) :
    tvObjective lam₁ lamTV (fun i v => spin (x i v)) u Θ =
      ∑ i, logLoss (x i u) (2 * ∑ v, Θ i v * spin (x i v)) + lam₁ * ∑ i, ∑ v, |Θ i v| +
        lamTV * ∑ v, ∑ i : Fin (n - 1),
          |Θ ⟨i + 1, by have := i.isLt; omega⟩ v - Θ ⟨i, by have := i.isLt; omega⟩ v| := by
  simp only [tvObjective, ← neg_condLogLik_spin, Finset.sum_neg_distrib]

/-! ## Convexity of the two objectives -/

-- `-condLogLik` at any real vector is log-sum-exp of a linear map minus a linear map.
private theorem convexOn_neg_condLogLik (u : V) (x : V → ℝ) :
    ConvexOn ℝ Set.univ fun θu : {v // v ≠ u} → ℝ => -condLogLik u θu x := by
  let ℓ : ({v // v ≠ u} → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ fun v => x v
  have hℓ : ∀ θu, ℓ θu = ∑ v, θu v * x v := fun θu => by
    simp [ℓ, Fintype.linearCombination_apply, smul_eq_mul]
  have h := ((convexOn_logSumExp (ι := Fin 2)).comp_linearMap (LinearMap.pi ![ℓ, -ℓ])).add
    ((-(x u) • ℓ).convexOn convex_univ)
  rw [Set.preimage_univ] at h
  refine h.congr fun θu _ => ?_
  simp only [Function.comp_apply, Pi.add_apply, LinearMap.smul_apply, smul_eq_mul, logSumExp,
    Fin.sum_univ_two, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.neg_apply, hℓ, condLogLik]
  ring

/-- **Convexity of the kernel-smoothed neighbourhood objective.** Let $V$ be a finite set of nodes,
$u \in V$, and let $x^{t_0}, \dots, x^{t_{n - 1}} \in \mathbb R^V$ be observations at the points
$t_i = (i + 1)/n$, $0 \le i < n$, of the grid $\{1/n, 2/n, \dots, 1\}$ (none when $n = 0$). For a
nonnegative kernel $K : \mathbb R \to \mathbb R$, any bandwidth $h$ and time $\tau$, and a penalty
parameter $\lambda_1 \ge 0$, the objective

$$\theta_u \mapsto -\sum_{i = 0}^{n - 1} w^\tau_i \, \gamma(\theta_u; x^{t_i}) + \lambda_1
\sum_{v \ne u} |\theta_{uv}|$$

is convex on the space of all couplings $\theta_u = (\theta_{uv})_{v \ne u}$ of $u$. The condition
$\lambda_1 \ge 0$ is the source's; for $\lambda_1 < 0$ the objective need not be convex. Here
$w^\tau_i = K((t_i - \tau)/h) / \sum_j K((t_j - \tau)/h)$, with division by zero read as zero,
and $\gamma(\theta_u; x) = x_u \langle \theta_u, x_{\setminus u} \rangle -
\log(e^{\langle \theta_u, x_{\setminus u} \rangle} + e^{-\langle \theta_u, x_{\setminus u}
\rangle})$ with $\langle \theta_u, x_{\setminus u} \rangle = \sum_{v \ne u} \theta_{uv} x_v$.

Source: [M. Kolar, L. Song, A. Ahmed and E. P. Xing, *Estimating time-varying networks*
(abstract, p. 1; §2.1, (7), p. 9)][kolar2010timevarying], which describes both of its estimators
as convex optimization problems, for observations in $\{-1, 1\}^V$, a symmetric nonnegative
kernel and $\lambda_1 \ge 0$; the source does not prove it, and the proof is derived here. -/
theorem convexOn_smoothObjective {K : ℝ → ℝ} (hK : ∀ s, 0 ≤ K s) (h τ : ℝ) {lam₁ : ℝ}
    (hlam₁ : 0 ≤ lam₁) {n : ℕ} (x : Fin n → V → ℝ) (u : V) :
    ConvexOn ℝ Set.univ (smoothObjective K h τ lam₁ x u) := by
  have hw : ∀ i, 0 ≤ kernelWeight K h τ n i := fun i =>
    div_nonneg (hK _) (Finset.sum_nonneg fun j _ => hK _)
  have hdata : ConvexOn ℝ Set.univ fun θu : {v // v ≠ u} → ℝ =>
      ∑ i, kernelWeight K h τ n i * -condLogLik u θu (x i) :=
    MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ _
      fun i _ => (convexOn_neg_condLogLik u (x i)).smul (hw i)
  have hpen : ConvexOn ℝ Set.univ fun θu : {v // v ≠ u} → ℝ => ∑ v, |θu v| :=
    MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ _
      fun v _ => by
        simpa [Function.comp_def, Real.norm_eq_abs] using
          ((convexOn_norm (E := ℝ) convex_univ).comp_linearMap
            (LinearMap.proj (R := ℝ) (φ := fun _ : {v // v ≠ u} => ℝ) v))
  refine (hdata.add (hpen.smul hlam₁)).congr fun θu _ => ?_
  simp only [smoothObjective, Pi.add_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]

/-- **Convexity of the total-variation neighbourhood objective.** Let $V$ be a finite set of nodes,
$u \in V$, and let $x^{t_0}, \dots, x^{t_{n - 1}} \in \mathbb R^V$ be observations at the points
$t_i = (i + 1)/n$, $0 \le i < n$, of the grid $\{1/n, 2/n, \dots, 1\}$ (none when $n = 0$). For
penalty parameters $\lambda_1 \ge 0$ and $\lambda_{\mathrm{TV}} \ge 0$, the objective

$$(\theta^{t_i}_u)_{i < n} \mapsto -\sum_{i = 0}^{n - 1} \gamma(\theta^{t_i}_u; x^{t_i}) +
\lambda_1 \sum_{i = 0}^{n - 1} \sum_{v \ne u} |\theta^{t_i}_{uv}| + \lambda_{\mathrm{TV}}
\sum_{v \ne u} \sum_{i = 1}^{n - 1} \big|\theta^{t_i}_{uv} - \theta^{t_{i - 1}}_{uv}\big|$$

is convex on the space of all families of couplings
$\theta^{t_i}_u = (\theta^{t_i}_{uv})_{v \ne u}$ of $u$, one for each grid point. Both penalty
parameters are taken nonnegative, as $\lambda_1$ is in the source; with a negative one the
objective need not be convex. Here
$\gamma(\theta_u; x) = x_u \langle \theta_u, x_{\setminus u} \rangle -
\log(e^{\langle \theta_u, x_{\setminus u} \rangle} + e^{-\langle \theta_u, x_{\setminus u}
\rangle})$ with $\langle \theta_u, x_{\setminus u} \rangle = \sum_{v \ne u} \theta_{uv} x_v$.

Source: [M. Kolar, L. Song, A. Ahmed and E. P. Xing, *Estimating time-varying networks*
(§2.2, p. 10)][kolar2010timevarying], which states that the problem (10) is convex, for
observations in $\{-1, 1\}^V$, and writes the first sum of (10) as
$\sum_t \gamma(\theta^t_u; x^t)$; here that sum enters with a minus sign, as on the ATLAS
roadmap page
*Kernel-smoothed and total-variation neighbourhood selection for time-varying Ising networks*
and as the conditional log-likelihood does in the weighted log-likelihood (8) of §2.1 (p. 9). The
source does not prove the convexity, and the proof is derived here. -/
theorem convexOn_tvObjective {lam₁ lamTV : ℝ} (hlam₁ : 0 ≤ lam₁) (hlamTV : 0 ≤ lamTV) {n : ℕ}
    (x : Fin n → V → ℝ) (u : V) :
    ConvexOn ℝ Set.univ (tvObjective lam₁ lamTV x u) := by
  have habs : ∀ f : (Fin n → {v // v ≠ u} → ℝ) →ₗ[ℝ] ℝ, ConvexOn ℝ Set.univ fun Θ => |f Θ| :=
    fun f => by
      simpa [Function.comp_def, Real.norm_eq_abs] using
        (convexOn_norm (E := ℝ) convex_univ).comp_linearMap f
  let ev : Fin n → {v // v ≠ u} → (Fin n → {v // v ≠ u} → ℝ) →ₗ[ℝ] ℝ := fun i v =>
    (LinearMap.proj (R := ℝ) (φ := fun _ : {v // v ≠ u} => ℝ) v).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => {v // v ≠ u} → ℝ) i)
  have hdata : ConvexOn ℝ Set.univ fun Θ : Fin n → {v // v ≠ u} → ℝ =>
      ∑ i, -condLogLik u (Θ i) (x i) :=
    MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ _ fun i _ => by
      simpa [Function.comp_def] using
        (convexOn_neg_condLogLik u (x i)).comp_linearMap
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => {v // v ≠ u} → ℝ) i)
  have hl1 : ConvexOn ℝ Set.univ fun Θ : Fin n → {v // v ≠ u} → ℝ => ∑ i, ∑ v, |Θ i v| :=
    MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ _ fun i _ =>
      MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ _ fun v _ =>
        habs (ev i v)
  have htv : ConvexOn ℝ Set.univ fun Θ : Fin n → {v // v ≠ u} → ℝ =>
      ∑ v, ∑ i : Fin (n - 1),
        |Θ ⟨i + 1, by have := i.isLt; omega⟩ v - Θ ⟨i, by have := i.isLt; omega⟩ v| :=
    MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ _ fun v _ =>
      MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum convex_univ _ fun i _ =>
        habs (ev ⟨i + 1, by have := i.isLt; omega⟩ v - ev ⟨i, by have := i.isLt; omega⟩ v)
  refine ((hdata.add (hl1.smul hlam₁)).add (htv.smul hlamTV)).congr fun Θ _ => ?_
  simp only [tvObjective, Pi.add_apply, smul_eq_mul, Finset.sum_neg_distrib]

end Cslib.MachineLearning.GraphicalModels.TimeVaryingIsing
