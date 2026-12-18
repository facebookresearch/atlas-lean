/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.ProbabilisticOracleProgram
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# Expected query cost of a probabilistic oracle program

A probabilistic oracle program makes private draws and asks queries of a stateful handler, whose
reply to a query is a random pair of a response and a next state. Given a cost `c q : ℕ` for each
query, this file defines the expected total cost of the queries asked in a run, together with the
worst-case cost and the set of queries a program can make, and proves four facts about the
expected cost.

## Main definitions

* `runWithQueryLog A h σ₀`: the run of `A` against `h` from `σ₀`, as a law on the output, the final
  state and the list of the queries asked, in order. It is `runProbabilisticOracle` for the handler
  that runs `h` and appends each query to a list kept beside the state.
* `expectedQueryCost A h σ₀ c`: the expectation of the total cost of that list, with
  `PMF.expectENN`; it is valued in `ℝ≥0∞`, so a divergent expectation is `∞`.
* `worstCaseQueryCost A c`: the total cost of the queries along a path of `A`, maximized over all
  outcomes of the draws and all responses, as a supremum in `ℕ∞`. It is `⊤` when the costs of the
  paths are unbounded; at a query with no possible response, the path ends and the query is charged.
* `possibleQueries A`: the queries at the query nodes of `A`, over all outcomes and responses.

## Main results

* `expectedQueryCost_pure`, `expectedQueryCost_sampleThen`, `expectedQueryCost_queryThen`: the
  computation rules, by the first step of the run.
* `expectedQueryCost_le_worstCaseQueryCost`: the expected cost is at most the worst-case cost.
* `expectedQueryCost_le_of_oracleBounded`: under unit cost, a program that makes at most `B`
  queries along every path (`OracleBounded B A`, private draws not counted) has expected cost at
  most `B`. A program with `FreeM.IsQueryBounded B A`, which counts the private draws as well, has
  `OracleBounded B A`, so the bound also holds under that hypothesis
  (`CSLibExtTest.Crypto.Framework.ExpectedQueryCostTests` checks this).
* `expectedQueryCost_bind`: the expected cost of `A.bind k` is that of `A` plus the expected cost of
  the continuation, averaged over the output and the final state of the run of `A`. The
  continuation starts from the final state of `A`, so against a stateful handler the expected cost
  of `A.bind fun _ => A'` from `σ₀` can differ from the sum of the expected costs of `A` and `A'`
  from `σ₀`; the tests give an example.
* `expectedQueryCost_congr`: two handlers that agree at every state on the queries in
  `possibleQueries A` give `A` the same expected cost.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
  (§2.3.3, pp. 32–34)][boneh2023cryptography]
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open scoped ENNReal

universe u v w

variable {Smp : SampleFam.{u}} {P : PFunctor.{u, u}} {σ : Type v} {X : Type w}

/-- **Run of a probabilistic oracle program with its list of queries.** Let $Q$ be a set of
queries, each $q \in Q$ with a set $R(q)$ of possible responses, and let $(\mu_i)_{i \in I}$ be
probability mass functions, $\mu_i$ on a set $O(i)$ of outcomes, the laws of the private draws. A
probabilistic oracle program with values in a set $X$ is a well-founded tree whose leaves carry
values in $X$ and whose inner nodes are queries $q \in Q$, with one subtree $T_r$ for each response
$r \in R(q)$, and private draws $i \in I$, with one subtree $T_b$ for each outcome $b \in O(i)$. Let
$\Sigma$ be a set of states and let $h$ be a handler: for each state $\sigma \in \Sigma$ and query
$q \in Q$, a probability mass function $h(\sigma, q)$ on $R(q) \times \Sigma$, the joint law of the
response and the next state.

For a program $T$, a state $\sigma \in \Sigma$ and a finite sequence $\ell$ of queries, let
$\rho(T, \sigma, \ell)$ be the probability mass function on the triples $(x, \tau, \ell')$ of a
value $x \in X$, a state $\tau \in \Sigma$ and a finite sequence $\ell'$ of queries defined by
recursion on $T$:
* $\rho(T, \sigma, \ell)$ is the point mass at $(x, \sigma, \ell)$ if $T$ is a leaf with value $x$;
* $\rho(T, \sigma, \ell) = \sum_{b \in O(i)} \mu_i(b)\, \rho(T_b, \sigma, \ell)$ if $T$ is a
  private draw $i$;
* $\rho(T, \sigma, \ell) = \sum_{(r, \tau) \in R(q) \times \Sigma} h(\sigma, q)(r, \tau)\,
  \rho(T_r, \tau, \ell q)$ if $T$ is a query $q$, where $\ell q$ is $\ell$ followed by $q$.

The run of a program $A$ against $h$ from a state $\sigma_0 \in \Sigma$ with its list of queries is
$\rho(A, \sigma_0, \varepsilon)$, where $\varepsilon$ is the empty sequence.

Source: introduced here. [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6 (§2.3.3, p. 32)][boneh2023cryptography] runs an adversary, an interactive machine that
makes random choices, against its environment and measures its running time over the whole
interaction; it keeps no list of the queries asked. -/
noncomputable def runWithQueryLog (A : (WithSample Smp P).FreeM X)
    (h : (s : σ) → (q : P.A) → PMF (P.B q × σ)) (σ₀ : σ) : PMF (X × σ × List P.A) :=
  runProbabilisticOracle (fun s q => (h s.1 q).map fun p => (p.1, p.2, s.2 ++ [q])) A (σ₀, [])

/-- **Expected query cost of a probabilistic oracle program.** Let $Q$ be a set of queries, each
$q \in Q$ with a set $R(q)$ of possible responses, let $c : Q \to \mathbb{N}$ assign a cost to each
query, and let $(\mu_i)_{i \in I}$ be probability mass functions, $\mu_i$ on a set $O(i)$ of
outcomes, the laws of the private draws. Let $A$ be a probabilistic oracle program with values in a
set $X$: a well-founded tree whose leaves carry values in $X$ and whose inner nodes are queries
$q \in Q$, with one subtree $T_r$ for each response $r \in R(q)$, and private draws $i \in I$, with
one subtree $T_b$ for each outcome $b \in O(i)$. Let $\Sigma$ be a set of states, let $h$ be a
handler, giving for each state $\sigma \in \Sigma$ and query $q \in Q$ a probability mass function
$h(\sigma, q)$ on $R(q) \times \Sigma$, the joint law of the response and the next state, and let
$\sigma_0 \in \Sigma$.

Let $\rho$ be the law of the run of $A$ against $h$ from $\sigma_0$ with its list of queries: the
probability mass function on the triples $(x, \sigma, \ell)$ of a value $x \in X$, a state
$\sigma \in \Sigma$ and a finite sequence $\ell$ of queries obtained by running $A$ from the state
$\sigma_0$ and the empty sequence, where a leaf with value $x$ ends the run with $(x, \sigma, \ell)$
for the current state $\sigma$ and sequence $\ell$; a private draw $i$ draws $b$ from $\mu_i$ and
runs $T_b$ with the same state and sequence; and a query $q$ at the state $\sigma$ draws
$(r, \tau)$ from $h(\sigma, q)$ and runs $T_r$ from the state $\tau$, with $q$ appended to the
sequence. The expected query cost of $A$ against $h$ from $\sigma_0$ under $c$ is

$$\sum_{(x, \sigma, \ell)} \rho(x, \sigma, \ell) \sum_{j = 1}^{m} c(q_j),$$

where the outer sum runs over all triples and $\ell = (q_1, \dots, q_m)$. The sum is taken in
$[0, \infty]$ and is $\infty$ when it diverges.

Source: introduced here. [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6 (§2.3.3, p. 32; Definition 2.8 and its footnote 1, p. 30; Definition 2.11,
p. 33)][boneh2023cryptography] measures how long an interactive machine runs by the steps it takes
over a whole run, which depends both on the machine's own random choices and on its environment
(p. 32). The book bounds such step counts up to a negligible probability (Definitions 2.8 and
2.11), mentions a bound on the expected running time only as an alternative that it sets aside
(footnote 1), and does not define an expected query cost. -/
noncomputable def expectedQueryCost (A : (WithSample Smp P).FreeM X)
    (h : (s : σ) → (q : P.A) → PMF (P.B q × σ)) (σ₀ : σ) (c : P.A → ℕ) : ℝ≥0∞ :=
  (runWithQueryLog A h σ₀).expectENN fun r => ((r.2.2.map c).sum : ℝ≥0∞)

/-- **Worst-case query cost of a probabilistic oracle program.** Let $Q$ be a set of queries, each
$q \in Q$ with a set $R(q)$ of possible responses, let $c : Q \to \mathbb{N}$ assign a cost to each
query, and let $(\mu_i)_{i \in I}$ be probability mass functions, $\mu_i$ on a set $O(i)$ of
outcomes, the laws of the private draws. A probabilistic oracle program with values in a set $X$ is
a well-founded tree whose leaves carry values in $X$ and whose inner nodes are queries $q \in Q$,
with one subtree $T_r$ for each response $r \in R(q)$, and private draws $i \in I$, with one subtree
$T_b$ for each outcome $b \in O(i)$. The worst-case query cost, or worst-case budget,
$W(T) \in \mathbb{N} \cup \{\infty\}$ of such a program $T$ under $c$ is defined by recursion on
$T$:
* $W(T) = 0$ if $T$ is a leaf;
* $W(T) = \sup_{b \in O(i)} W(T_b)$ if $T$ is a private draw $i$;
* $W(T) = c(q) + \sup_{r \in R(q)} W(T_r)$ if $T$ is a query $q$.

The suprema run over every outcome and every response, whatever its probability, and are taken in
$\mathbb{N} \cup \{\infty\}$, where $\infty$ is the largest element and $n + \infty = \infty$ for
every $n$; the supremum of an empty family is $0$, the case of a query with no possible response.

Source: introduced here. [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6 (§4.1, Attack Game 4.1, p. 98; §2.3.3, p. 34)][boneh2023cryptography] calls an
adversary making no more than $Q$ queries a $Q$-query adversary (p. 98), and bounds how many
queries an efficient adversary makes by a poly-bounded value, up to a negligible probability
(p. 34); every query counts once there. -/
noncomputable def worstCaseQueryCost (A : (WithSample Smp P).FreeM X) (c : P.A → ℕ) : ℕ∞ :=
  match A with
  | .pure _ => 0
  | .liftBind (.inl _) k => ⨆ b, worstCaseQueryCost (k b) c
  | .liftBind (.inr q) k => c q + ⨆ r, worstCaseQueryCost (k r) c

/-- **Queries a probabilistic oracle program can make.** Let $Q$ be a set of queries, each
$q \in Q$ with a set $R(q)$ of possible responses, and let $(\mu_i)_{i \in I}$ be probability mass
functions, $\mu_i$ on a set $O(i)$ of outcomes, the laws of the private draws. A probabilistic
oracle program with values in a set $X$ is a well-founded tree whose leaves carry values in $X$ and
whose inner nodes are queries $q \in Q$, with one subtree $T_r$ for each response $r \in R(q)$, and
private draws $i \in I$, with one subtree $T_b$ for each outcome $b \in O(i)$. The set
$\Pi(T) \subseteq Q$ of queries that such a program $T$ can make is defined by recursion on $T$:
* $\Pi(T) = \emptyset$ if $T$ is a leaf;
* $\Pi(T) = \bigcup_{b \in O(i)} \Pi(T_b)$ if $T$ is a private draw $i$;
* $\Pi(T) = \{q\} \cup \bigcup_{r \in R(q)} \Pi(T_r)$ if $T$ is a query $q$.

The unions run over every outcome and every response, whatever its probability.

Source: introduced here. -/
def possibleQueries (A : (WithSample Smp P).FreeM X) : Set P.A :=
  match A with
  | .pure _ => ∅
  | .liftBind (.inl _) k => ⋃ b, possibleQueries (k b)
  | .liftBind (.inr q) k => insert q (⋃ r, possibleQueries (k r))

/-! ### Computation rules -/

-- The handler of a run with its list of queries: `h` acts on the first component of the state,
-- and the query is appended to the list in the second component.
private noncomputable def logHandler (h : (s : σ) → (q : P.A) → PMF (P.B q × σ)) :
    (s : σ × List P.A) → (q : P.A) → PMF (P.B q × (σ × List P.A)) :=
  fun s q => (h s.1 q).map fun p => (p.1, p.2, s.2 ++ [q])

private theorem expectENN_pure_aux {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    (PMF.pure a).expectENN f = f a := by
  rw [PMF.expectENN_eq_sum_of_finite_support _ {a} fun b hb => by
    simpa [PMF.pure_apply] using hb]
  simp

private theorem expectENN_bind_aux {α β : Type*} (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    (p.bind f).expectENN g = p.expectENN fun a => (f a).expectENN g := by
  simp only [PMF.expectENN, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
    mul_assoc]
  exact tsum_comm

private theorem expectENN_le_aux {α : Type*} (p : PMF α) {f : α → ℝ≥0∞} {m : ℝ≥0∞}
    (hf : ∀ a, f a ≤ m) : p.expectENN f ≤ m :=
  (tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (hf a) zero_le).trans_eq
    (p.expectENN_const m)

variable (h : (s : σ) → (q : P.A) → PMF (P.B q × σ))

-- Starting from the list `ℓ` prepends `ℓ` to the list of queries of the run.
private theorem run_logHandler (A : (WithSample Smp P).FreeM X) (s : σ) (ℓ : List P.A) :
    runProbabilisticOracle (logHandler h) A (s, ℓ) =
      (runProbabilisticOracle (logHandler h) A (s, [])).map fun r => (r.1, r.2.1, ℓ ++ r.2.2) :=
  match A with
  | .pure x => by simp [runProbabilisticOracle, PMF.pure_map]
  | .liftBind (.inl i) k => by
    change (Smp.dist i).bind (fun b => runProbabilisticOracle (logHandler h) (k b) (s, ℓ)) =
      ((Smp.dist i).bind fun b => runProbabilisticOracle (logHandler h) (k b) (s, [])).map _
    rw [PMF.map_bind]
    exact congrArg (PMF.bind (Smp.dist i)) (funext fun b => run_logHandler (k b) s ℓ)
  | .liftBind (.inr q) k => by
    change (logHandler h (s, ℓ) q).bind
        (fun p => runProbabilisticOracle (logHandler h) (k p.1) p.2) =
      ((logHandler h (s, []) q).bind fun p =>
        runProbabilisticOracle (logHandler h) (k p.1) p.2).map _
    simp only [logHandler, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind (h s q)) (funext fun p => ?_)
    simp only [Function.comp_apply]
    rw [run_logHandler (k p.1) p.2 (ℓ ++ [q]), run_logHandler (k p.1) p.2 ([] ++ [q]),
      PMF.map_comp]
    congr 1
    funext r
    simp

/-- **A return has expected query cost zero.** Let $Q$ be a set of queries, each $q \in Q$ with a
set $R(q)$ of possible responses, let $(\mu_i)_{i \in I}$ be probability mass functions, $\mu_i$ on
a set $O(i)$ of outcomes, and let $c : Q \to \mathbb{N}$ assign a cost to each query. A program with
values in a set $X$ is a well-founded tree whose leaves carry values in $X$ and whose inner nodes
are queries $q \in Q$, with one subtree for each response in $R(q)$, and private draws $i \in I$,
with one subtree for each outcome in $O(i)$. Let $\Sigma$ be a set of states and $h$ a handler,
giving for each state $\sigma \in \Sigma$ and query $q \in Q$ a probability mass function
$h(\sigma, q)$ on $R(q) \times \Sigma$, the joint law of the response and the next state. The
expected query cost of a program $T$ from a state $\sigma$ is the expectation, in $[0, \infty]$, of
the total cost $c(q_1) + \dots + c(q_m)$ of the queries $q_1, \dots, q_m$ asked when $T$ is run
from $\sigma$, where a private draw $i$ draws its outcome from $\mu_i$ and keeps the state, and a
query $q$ at a state $\tau$ draws the response and the next state from $h(\tau, q)$.

For every $x \in X$ and $\sigma_0 \in \Sigma$, the program that returns $x$ at once, the tree with a
single leaf carrying $x$, has expected query cost $0$ from $\sigma_0$.

Source: derived here. -/
@[simp] theorem expectedQueryCost_pure (x : X) (σ₀ : σ) (c : P.A → ℕ) :
    expectedQueryCost (Smp := Smp) (pure x) h σ₀ c = 0 := by
  simp [expectedQueryCost, runWithQueryLog, expectENN_pure_aux]

/-- **Expected query cost of a private draw.** Let $Q$ be a set of queries, each $q \in Q$ with a
set $R(q)$ of possible responses, let $(\mu_i)_{i \in I}$ be probability mass functions, $\mu_i$ on
a set $O(i)$ of outcomes, and let $c : Q \to \mathbb{N}$ assign a cost to each query. A program with
values in a set $X$ is a well-founded tree whose leaves carry values in $X$ and whose inner nodes
are queries $q \in Q$, with one subtree for each response in $R(q)$, and private draws $i \in I$,
with one subtree for each outcome in $O(i)$. Let $\Sigma$ be a set of states and $h$ a handler,
giving for each state $\sigma \in \Sigma$ and query $q \in Q$ a probability mass function
$h(\sigma, q)$ on $R(q) \times \Sigma$, the joint law of the response and the next state. Write
$E(T, \sigma)$ for the expected query cost of a program $T$ from a state $\sigma$: the expectation,
in $[0, \infty]$, of the total cost $c(q_1) + \dots + c(q_m)$ of the queries $q_1, \dots, q_m$ asked
when $T$ is run from $\sigma$, where a private draw $i$ draws its outcome from $\mu_i$ and keeps the
state, and a query $q$ at a state $\tau$ draws the response and the next state from $h(\tau, q)$.

Let $i \in I$, for each $b \in O(i)$ let $T_b$ be a program with values in $X$, and let $T$ be the
program that draws $b$ from $\mu_i$ and continues with $T_b$. Then, for every $\sigma_0 \in \Sigma$,

$$E(T, \sigma_0) = \sum_{b \in O(i)} \mu_i(b)\, E(T_b, \sigma_0),$$

the sum being taken in $[0, \infty]$.

Source: derived here. -/
@[simp] theorem expectedQueryCost_sampleThen (i : Smp.ι)
    (k : Smp.B i → (WithSample Smp P).FreeM X) (σ₀ : σ) (c : P.A → ℕ) :
    expectedQueryCost (sampleThen i k) h σ₀ c =
      (Smp.dist i).expectENN fun b => expectedQueryCost (k b) h σ₀ c := by
  rw [expectedQueryCost, runWithQueryLog, runProbabilisticOracle_sampleThen, expectENN_bind_aux]
  rfl

/-- **Expected query cost of a query.** Let $Q$ be a set of queries, each $q \in Q$ with a set
$R(q)$ of possible responses, let $(\mu_i)_{i \in I}$ be probability mass functions, $\mu_i$ on a
set $O(i)$ of outcomes, and let $c : Q \to \mathbb{N}$ assign a cost to each query. A program with
values in a set $X$ is a well-founded tree whose leaves carry values in $X$ and whose inner nodes
are queries $q \in Q$, with one subtree for each response in $R(q)$, and private draws $i \in I$,
with one subtree for each outcome in $O(i)$. Let $\Sigma$ be a set of states and $h$ a handler,
giving for each state $\sigma \in \Sigma$ and query $q \in Q$ a probability mass function
$h(\sigma, q)$ on $R(q) \times \Sigma$, the joint law of the response and the next state. Write
$E(T, \sigma)$ for the expected query cost of a program $T$ from a state $\sigma$: the expectation,
in $[0, \infty]$, of the total cost $c(q_1) + \dots + c(q_m)$ of the queries $q_1, \dots, q_m$ asked
when $T$ is run from $\sigma$, where a private draw $i$ draws its outcome from $\mu_i$ and keeps the
state, and a query $q$ at a state $\tau$ draws the response and the next state from $h(\tau, q)$.

Let $q \in Q$, for each $r \in R(q)$ let $T_r$ be a program with values in $X$, and let $T$ be the
program that asks $q$ and continues with $T_r$ on the response $r$. Then, for every
$\sigma_0 \in \Sigma$,

$$E(T, \sigma_0) = c(q) + \sum_{(r, \tau) \in R(q) \times \Sigma} h(\sigma_0, q)(r, \tau)\,
E(T_r, \tau),$$

the sum being taken in $[0, \infty]$.

Source: derived here. -/
@[simp] theorem expectedQueryCost_queryThen (q : P.A)
    (k : P.B q → (WithSample Smp P).FreeM X) (σ₀ : σ) (c : P.A → ℕ) :
    expectedQueryCost (queryThen q k) h σ₀ c =
      c q + (h σ₀ q).expectENN fun p => expectedQueryCost (k p.1) h p.2 c := by
  have hrun : runWithQueryLog (queryThen q k) h σ₀ = (h σ₀ q).bind fun p =>
      (runWithQueryLog (k p.1) h p.2).map fun r => (r.1, r.2.1, q :: r.2.2) := by
    change (logHandler h (σ₀, []) q).bind
      (fun p => runProbabilisticOracle (logHandler h) (k p.1) p.2) = _
    simp only [logHandler, PMF.bind_map]
    refine congrArg (PMF.bind (h σ₀ q)) (funext fun p => ?_)
    simp only [Function.comp_apply]
    exact run_logHandler h (k p.1) p.2 _
  have hcost : ∀ p : P.B q × σ, ((runWithQueryLog (k p.1) h p.2).map
      fun r => (r.1, r.2.1, q :: r.2.2)).expectENN (fun r => ((r.2.2.map c).sum : ℝ≥0∞)) =
      c q + expectedQueryCost (k p.1) h p.2 c := by
    intro p
    rw [PMF.expectENN_map, expectedQueryCost, ← PMF.expectENN_const
      (runWithQueryLog (k p.1) h p.2) (c q : ℝ≥0∞), ← PMF.expectENN_add]
    congr 1
    funext r
    simp
  rw [expectedQueryCost, hrun, expectENN_bind_aux]
  simp_rw [hcost]
  rw [show (fun p : P.B q × σ => (c q : ℝ≥0∞) + expectedQueryCost (k p.1) h p.2 c) =
      (fun _ => (c q : ℝ≥0∞)) + fun p => expectedQueryCost (k p.1) h p.2 c from rfl,
    PMF.expectENN_add, PMF.expectENN_const]

/-! ### Bounds, sequential composition and agreeing handlers -/

/-- **The expected query cost is at most the worst-case query cost.** Let $Q$ be a set of queries,
each $q \in Q$ with a set $R(q)$ of possible responses, let $(\mu_i)_{i \in I}$ be probability mass
functions, $\mu_i$ on a set $O(i)$ of outcomes, and let $c : Q \to \mathbb{N}$ assign a cost to each
query. Let $A$ be a program with values in a set $X$: a well-founded tree whose leaves carry values
in $X$ and whose inner nodes are queries $q \in Q$, with one subtree $T_r$ for each response
$r \in R(q)$, and private draws $i \in I$, with one subtree $T_b$ for each outcome $b \in O(i)$. Let
$\Sigma$ be a set of states, let $h$ be a handler, giving for each state $\sigma \in \Sigma$ and
query $q \in Q$ a probability mass function $h(\sigma, q)$ on $R(q) \times \Sigma$, the joint law of
the response and the next state, and let $\sigma_0 \in \Sigma$.

Let $E$ be the expected query cost of $A$ from $\sigma_0$: the expectation, in $[0, \infty]$, of the
total cost $c(q_1) + \dots + c(q_m)$ of the queries $q_1, \dots, q_m$ asked when $A$ is run from
$\sigma_0$, where a private draw $i$ draws its outcome from $\mu_i$ and keeps the state, and a query
$q$ at a state $\sigma$ draws the response and the next state from $h(\sigma, q)$. Let
$W(A) \in \mathbb{N} \cup \{\infty\}$ be the worst-case query cost of $A$, defined by recursion on
the program: $W(T) = 0$ for a leaf, $W(T) = \sup_{b \in O(i)} W(T_b)$ for a private draw $i$, and
$W(T) = c(q) + \sup_{r \in R(q)} W(T_r)$ for a query $q$, the suprema running over every outcome
and every response and taken in $\mathbb{N} \cup \{\infty\}$, where $\infty$ is the largest element,
$n + \infty = \infty$, and the supremum of an empty family is $0$. Then $E \le W(A)$, where $W(A)$
is read in $[0, \infty]$.

Source: derived here. -/
theorem expectedQueryCost_le_worstCaseQueryCost (A : (WithSample Smp P).FreeM X) (σ₀ : σ)
    (c : P.A → ℕ) : expectedQueryCost A h σ₀ c ≤ worstCaseQueryCost A c :=
  match A with
  | .pure x => by rw [PFunctor.FreeM.pure_eq_pure, expectedQueryCost_pure]; exact zero_le
  | .liftBind (.inl i) k => by
    change expectedQueryCost (sampleThen i k) h σ₀ c ≤ _
    rw [expectedQueryCost_sampleThen, worstCaseQueryCost]
    exact expectENN_le_aux _ fun b => (expectedQueryCost_le_worstCaseQueryCost (k b) σ₀ c).trans
      (ENat.toENNReal_le.mpr (le_iSup (fun b => worstCaseQueryCost (k b) c) b))
  | .liftBind (.inr q) k => by
    change expectedQueryCost (queryThen q k) h σ₀ c ≤ _
    rw [expectedQueryCost_queryThen, worstCaseQueryCost, ENat.toENNReal_add, ENat.toENNReal_coe]
    gcongr
    exact expectENN_le_aux _ fun p =>
      (expectedQueryCost_le_worstCaseQueryCost (k p.1) p.2 c).trans
        (ENat.toENNReal_le.mpr (le_iSup (fun r => worstCaseQueryCost (k r) c) p.1))

-- Under unit cost, the worst-case query cost of a program with at most `B` queries along every
-- path is at most `B`.
private theorem worstCaseQueryCost_le_of_oracleBounded :
    ∀ {B : ℕ} {A : (WithSample Smp P).FreeM X}, OracleBounded B A →
      worstCaseQueryCost A (fun _ => 1) ≤ B
  | B, .pure _, _ => by simp [worstCaseQueryCost]
  | B, .liftBind (.inl i) k, hA => by
    have hk := (FreeM.costBoundedWith_liftBind_of_free (Q := WithSample Smp P)
      (cont := fun _ _ => True) (costly := Sum.isRight) (a := Sum.inl i) (k := k) rfl B).mp hA
    rw [worstCaseQueryCost]
    exact iSup_le fun b => worstCaseQueryCost_le_of_oracleBounded (hk b)
  | 0, .liftBind (.inr q) k, hA => absurd hA (FreeM.not_costBoundedWith_zero_of_costly rfl)
  | B + 1, .liftBind (.inr q) k, hA => by
    have hk := (FreeM.costBoundedWith_liftBind_of_costly (Q := WithSample Smp P)
      (cont := fun _ _ => True) (costly := Sum.isRight) (a := Sum.inr q) (k := k) rfl B).mp hA
    rw [worstCaseQueryCost, Nat.cast_add, Nat.cast_one, add_comm (B : ℕ∞)]
    gcongr
    exact iSup_le fun r => worstCaseQueryCost_le_of_oracleBounded (hk r)

/-- **Under unit cost, the expected query cost is at most the query bound.** Let $Q$ be a set of
queries, each $q \in Q$ with a set $R(q)$ of possible responses, and let $(\mu_i)_{i \in I}$ be
probability mass functions, $\mu_i$ on a set $O(i)$ of outcomes. Let $A$ be a program with values in
a set $X$: a well-founded tree whose leaves carry values in $X$ and whose inner nodes are queries
$q \in Q$, with one subtree for each response in $R(q)$, and private draws $i \in I$, with one
subtree for each outcome in $O(i)$. Let $B \in \mathbb{N}$ and suppose that $A$ asks at most $B$
queries along every path, whatever the outcomes of its draws and the responses to its queries,
private draws not being counted. Let $\Sigma$ be a set of states, let $h$ be a handler, giving for
each state $\sigma \in \Sigma$ and query $q \in Q$ a probability mass function $h(\sigma, q)$ on
$R(q) \times \Sigma$, the joint law of the response and the next state, and let
$\sigma_0 \in \Sigma$.

Then the expected query cost of $A$ from $\sigma_0$ under the unit cost, $c(q) = 1$ for every
$q \in Q$, is at most $B$. This expected query cost is the expectation, in $[0, \infty]$, of the
number of queries asked when $A$ is run from $\sigma_0$, where a private draw $i$ draws its outcome
from $\mu_i$ and keeps the state, and a query $q$ at a state $\sigma$ draws the response and the
next state from $h(\sigma, q)$.

Source: derived here. -/
theorem expectedQueryCost_le_of_oracleBounded (A : (WithSample Smp P).FreeM X) (σ₀ : σ)
    {B : ℕ} (hA : OracleBounded B A) : expectedQueryCost A h σ₀ (fun _ => 1) ≤ B :=
  (expectedQueryCost_le_worstCaseQueryCost h A σ₀ _).trans <| by
    simpa using ENat.toENNReal_le.mpr (worstCaseQueryCost_le_of_oracleBounded hA)

/-- **Expected query cost of a sequential composition.** Let $Q$ be a set of queries, each
$q \in Q$ with a set $R(q)$ of possible responses, let $(\mu_i)_{i \in I}$ be probability mass
functions, $\mu_i$ on a set $O(i)$ of outcomes, and let $c : Q \to \mathbb{N}$ assign a cost to each
query. A program with values in a set is a well-founded tree whose leaves carry values in that set
and whose inner nodes are queries $q \in Q$, with one subtree for each response in $R(q)$, and
private draws $i \in I$, with one subtree for each outcome in $O(i)$. Let $A$ be a program with
values in a set $X$, for each $x \in X$ let $k(x)$ be a program with values in a set $Y$, and let
$A \gg\!= k$ be the program obtained from $A$ by replacing each leaf with value $x$ by $k(x)$. Let
$\Sigma$ be a set of states, let $h$ be a handler, giving for each state $\sigma \in \Sigma$ and
query $q \in Q$ a probability mass function $h(\sigma, q)$ on $R(q) \times \Sigma$, the joint law of
the response and the next state, and let $\sigma_0 \in \Sigma$.

Run a program from a state as follows: a private draw $i$ draws its outcome from $\mu_i$ and keeps
the state, a query $q$ at a state $\sigma$ draws the response and the next state from
$h(\sigma, q)$, and a leaf ends the run with its value and the current state. Write $E(S, \sigma)$
for the expected query cost of a program $S$ from a state $\sigma$, the expectation, in
$[0, \infty]$, of the total cost $c(q_1) + \dots + c(q_m)$ of the queries $q_1, \dots, q_m$ asked
when $S$ is run from $\sigma$, and let $\pi$ be the law of the value and the final state of the run
of $A$ from $\sigma_0$, a probability mass function on $X \times \Sigma$. Then

$$E(A \gg\!= k, \sigma_0) = E(A, \sigma_0) + \sum_{(x, \sigma) \in X \times \Sigma} \pi(x, \sigma)\,
E(k(x), \sigma),$$

the sum being taken in $[0, \infty]$.

Source: derived here. -/
theorem expectedQueryCost_bind {Y : Type*} (A : (WithSample Smp P).FreeM X)
    (k : X → (WithSample Smp P).FreeM Y) (σ₀ : σ) (c : P.A → ℕ) :
    expectedQueryCost (A.bind k) h σ₀ c = expectedQueryCost A h σ₀ c +
      (runProbabilisticOracle h A σ₀).expectENN fun p => expectedQueryCost (k p.1) h p.2 c :=
  match A with
  | .pure x => by
    rw [PFunctor.FreeM.pure_eq_pure, expectedQueryCost_pure, zero_add]
    change _ = (PMF.pure (x, σ₀)).expectENN _
    rw [expectENN_pure_aux]
    rfl
  | .liftBind (.inl i) f => by
    change expectedQueryCost (sampleThen i fun b => (f b).bind k) h σ₀ c =
      expectedQueryCost (sampleThen i f) h σ₀ c +
        (runProbabilisticOracle h (sampleThen i f) σ₀).expectENN _
    rw [expectedQueryCost_sampleThen, expectedQueryCost_sampleThen,
      runProbabilisticOracle_sampleThen, expectENN_bind_aux, ← PMF.expectENN_add]
    exact congrArg (PMF.expectENN (Smp.dist i))
      (funext fun b => expectedQueryCost_bind (f b) k σ₀ c)
  | .liftBind (.inr q) f => by
    change expectedQueryCost (queryThen q fun r => (f r).bind k) h σ₀ c =
      expectedQueryCost (queryThen q f) h σ₀ c +
        (runProbabilisticOracle h (queryThen q f) σ₀).expectENN _
    rw [expectedQueryCost_queryThen, expectedQueryCost_queryThen,
      runProbabilisticOracle_queryThen, expectENN_bind_aux, add_assoc, ← PMF.expectENN_add]
    exact congrArg (fun e => (c q : ℝ≥0∞) + PMF.expectENN (h σ₀ q) e)
      (funext fun p => expectedQueryCost_bind (f p.1) k p.2 c)

/-- **Handlers that agree on the queries of a program give it the same expected query cost.** Let
$Q$ be a set of queries, each $q \in Q$ with a set $R(q)$ of possible responses, let
$(\mu_i)_{i \in I}$ be probability mass functions, $\mu_i$ on a set $O(i)$ of outcomes, and let
$c : Q \to \mathbb{N}$ assign a cost to each query. Let $A$ be a program with values in a set $X$: a
well-founded tree whose leaves carry values in $X$ and whose inner nodes are queries $q \in Q$, with
one subtree for each response in $R(q)$, and private draws $i \in I$, with one subtree for each
outcome in $O(i)$. Let $\Pi(A) \subseteq Q$ be the set of queries that $A$ can make: the queries at
the query nodes of $A$, over every outcome of its draws and every response to its queries. Let
$\Sigma$ be a set of states, let $\sigma_0 \in \Sigma$, and let $h$ and $h'$ be handlers, each
giving for each state $\sigma \in \Sigma$ and query $q \in Q$ a probability mass function on
$R(q) \times \Sigma$, the joint law of the response and the next state, such that
$h(\sigma, q) = h'(\sigma, q)$ for every state $\sigma \in \Sigma$ and every query $q \in \Pi(A)$.

Then the expected query costs of $A$ from $\sigma_0$ against $h$ and against $h'$ are equal. Here
the expected query cost of $A$ against a handler $g$ from $\sigma_0$ is the expectation, in
$[0, \infty]$, of the total cost $c(q_1) + \dots + c(q_m)$ of the queries $q_1, \dots, q_m$ asked
when $A$ is run from $\sigma_0$, where a private draw $i$ draws its outcome from $\mu_i$ and keeps
the state, and a query $q$ at a state $\sigma$ draws the response and the next state from
$g(\sigma, q)$.

Source: derived here. -/
theorem expectedQueryCost_congr (A : (WithSample Smp P).FreeM X)
    {h' : (s : σ) → (q : P.A) → PMF (P.B q × σ)}
    (hh : ∀ q ∈ possibleQueries A, ∀ s, h s q = h' s q) (σ₀ : σ) (c : P.A → ℕ) :
    expectedQueryCost A h σ₀ c = expectedQueryCost A h' σ₀ c :=
  match A with
  | .pure x => by rw [PFunctor.FreeM.pure_eq_pure, expectedQueryCost_pure, expectedQueryCost_pure]
  | .liftBind (.inl i) k => by
    change expectedQueryCost (sampleThen i k) h σ₀ c = expectedQueryCost (sampleThen i k) h' σ₀ c
    rw [expectedQueryCost_sampleThen, expectedQueryCost_sampleThen]
    refine congrArg (PMF.expectENN (Smp.dist i)) (funext fun b => ?_)
    refine expectedQueryCost_congr (k b) (fun q hq s => hh q ?_ s) σ₀ c
    rw [possibleQueries]
    exact Set.mem_iUnion.mpr ⟨b, hq⟩
  | .liftBind (.inr q) k => by
    change expectedQueryCost (queryThen q k) h σ₀ c = expectedQueryCost (queryThen q k) h' σ₀ c
    have hq : q ∈ possibleQueries (.liftBind (.inr q) k : (WithSample Smp P).FreeM X) := by
      rw [possibleQueries]
      exact Set.mem_insert q _
    rw [expectedQueryCost_queryThen, expectedQueryCost_queryThen, hh q hq σ₀]
    refine congrArg (fun e => (c q : ℝ≥0∞) + PMF.expectENN (h' σ₀ q) e) (funext fun p => ?_)
    refine expectedQueryCost_congr (k p.1) (fun q' hq' s => hh q' ?_ s) p.2 c
    rw [possibleQueries]
    exact Set.mem_insert_of_mem q (Set.mem_iUnion.mpr ⟨p.1, hq'⟩)

end Cslib.Crypto.Framework
