/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.ProbabilisticOracleProgram

/-!
# Oracle substitution

`simulate S A` replaces each oracle query `q` of a probabilistic oracle program `A` by a program
`S q` over a second interface, and keeps the private draws of `A`. Run against a stateful handler
`h` of the second interface, `simulate S A` has the law of output and final state that `A` has
against the handler that answers a query `q` from a state `t` with the law of output and final
state of `S q` run against `h` from `t`. The proof goes by induction on `A`: the substitution leaves
a return as it is and keeps a private draw, substituting into its continuations, and at a query,
`runProbabilisticOracle_bind` splits the run of `S q` followed by the continuation.

Queries are counted by `OracleBounded`, in which private draws are free. With that count, a
program of at most `B` queries whose queries are replaced by programs of at most `c` queries makes
at most `B * c` queries, which is `oracleBounded_simulate`.

## Main results

* `runProbabilisticOracle_simulate`: the run of `simulate S A` against `h` is the run of `A`
  against the handler induced by `S` and `h`.
* `oracle_substitution`: that identity for every handler and initial state, the bound `B * c` on
  the queries of `simulate S A`, and the private draws kept by the substitution.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (§2.3.3, the
  composition of two interactive machines and Definition 2.12, p. 33)][boneh2023cryptography]
-/

public section

namespace Cslib.Crypto.Framework

universe u v w

/-- **Running a program whose queries are replaced by programs.**

Let $P$ and $P'$ be oracle interfaces: $P$ has a type of queries and, for each query $q$ of $P$,
a type $R(q)$ of replies to $q$; likewise $P'$ has a type of queries and, for each query $q'$ of
$P'$, a type $R'(q')$ of replies. Let $I$ be a type of private sampling operations, each operation
$i \in I$ having a type $C_i$ of outcomes and a probability mass function $\mu_i$ on $C_i$. The
types of queries, replies, sampling operations and outcomes lie in one common universe. A program
over $P$ returning values in a type $Y$ is a well-founded tree each node of which either returns
an element of $Y$, or asks a query $q$ of $P$ and continues with a program chosen by the reply in
$R(q)$, or draws an outcome $b \in C_i$ of an operation $i \in I$ and continues with a program
chosen by $b$. Programs over $P'$ are defined in the same way, with the same sampling operations.

Let $X$ be a type, let $A$ be a program over $P$ returning values in $X$, and let $S$ assign to
every query $q$ of $P$ a program $S(q)$ over $P'$ returning values in $R(q)$. Let $A[S]$ be the
program over $P'$ obtained from $A$ by recursion on the tree: a return of $x$ stays a return of
$x$; a draw from $\mu_i$ continued by $k$ becomes the same draw continued by $b \mapsto k(b)[S]$;
and a query $q$ continued by $k$ becomes the program that runs $S(q)$ and, on the value $r$ that
$S(q)$ returns, continues with $k(r)[S]$.

Let $\Sigma$ be a type of states. A stateful handler of $P'$ with states in $\Sigma$ gives, for
every state $t \in \Sigma$ and every query $q'$ of $P'$, a probability mass function on pairs of a
reply in $R'(q')$ and a next state in $\Sigma$. The run of a program against a stateful handler
$g$ from a state $t$ is a probability mass function on pairs of a returned value and a final state,
defined by recursion on the program: a return of $y$ gives the point mass at $(y, t)$; a draw from
$\mu_i$ continued by $k$ draws $b$ from $\mu_i$ and then runs $k(b)$ from $t$; and a query
continued by $k$ draws a reply $r$ and a next state $t'$ jointly from the mass function that $g$
gives at the state $t$ and that query, and then runs $k(r)$ from $t'$. Stateful handlers of $P$
and their runs are defined in the same way.

Let $h$ be a stateful handler of $P'$ with states in $\Sigma$, and let $h_S$ be the stateful
handler of $P$ with states in $\Sigma$ that, at a state $t$ and a query $q$ of $P$, gives the run
of $S(q)$ against $h$ from $t$: a probability mass function on pairs of a reply in $R(q)$ and a
state in $\Sigma$. Then, for every state $s \in \Sigma$, the run of $A[S]$ against $h$ from $s$
and the run of $A$ against $h_S$ from $s$ are the same probability mass function on pairs of a
value in $X$ and a state in $\Sigma$.

Source: derived here, after [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6 (§2.3.3, the composition of two interactive machines and Definition 2.12,
p. 33)][boneh2023cryptography]. -/
theorem runProbabilisticOracle_simulate {Smp : SampleFam.{u}} {P P' : PFunctor.{u, u}}
    {σ : Type v} {X : Type w} (S : (q : P.A) → (WithSample Smp P').FreeM (P.B q))
    (h : σ → (q' : P'.A) → PMF (P'.B q' × σ)) :
    ∀ (A : (WithSample Smp P).FreeM X) (s : σ),
      runProbabilisticOracle h (simulate S A) s =
        runProbabilisticOracle (fun t q => runProbabilisticOracle h (S q) t) A s
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, s => by
    change runProbabilisticOracle h (sampleThen i fun b => simulate S (k b)) s =
      runProbabilisticOracle _ (sampleThen i k) s
    rw [runProbabilisticOracle_sampleThen, runProbabilisticOracle_sampleThen]
    exact congrArg (PMF.bind (Smp.dist i)) (funext fun b =>
      runProbabilisticOracle_simulate S h (k b) s)
  | .liftBind (.inr q) k, s => by
    change runProbabilisticOracle h ((S q).bind fun r => simulate S (k r)) s =
      runProbabilisticOracle _ (queryThen q k) s
    rw [runProbabilisticOracle_bind, runProbabilisticOracle_queryThen]
    exact congrArg (PMF.bind _) (funext fun p =>
      runProbabilisticOracle_simulate S h (k p.1) p.2)

/-- **Oracle substitution: running a program against a simulated interface.**

Let $P$ and $P'$ be oracle interfaces: $P$ has a type of queries and, for each query $q$ of $P$,
a type $R(q)$ of replies to $q$; likewise $P'$ has a type of queries and, for each query $q'$ of
$P'$, a type $R'(q')$ of replies. Let $I$ be a type of private sampling operations, each operation
$i \in I$ having a type $C_i$ of outcomes and a probability mass function $\mu_i$ on $C_i$. The
types of queries, replies, sampling operations and outcomes lie in one common universe. A program
over $P$ returning values in a type $Y$ is a well-founded tree each node of which either returns
an element of $Y$, or asks a query $q$ of $P$ and continues with a program chosen by the reply in
$R(q)$, or draws an outcome $b \in C_i$ of an operation $i \in I$ and continues with a program
chosen by $b$. Programs over $P'$ are defined in the same way, with the same sampling operations.
A program makes at most $n$ queries when every path through its tree, whatever the outcomes of its
draws and the replies it receives, asks at most $n$ queries; draws are not counted.

Let $X$ be a type, let $A$ be a program over $P$ returning values in $X$, and let $S$ assign to
every query $q$ of $P$ a program $S(q)$ over $P'$ returning values in $R(q)$. For every program
$T$ over $P$ returning values in $X$, let $T[S]$ be the program over $P'$ obtained from $T$ by
recursion on the tree: a return of $x$ stays a return of $x$; a draw from $\mu_i$ continued by $k$
becomes the same draw continued by $b \mapsto k(b)[S]$; and a query $q$ continued by $k$ becomes
the program that runs $S(q)$ and, on the value $r$ that $S(q)$ returns, continues with $k(r)[S]$.

For a type $\Sigma$ of states, a stateful handler of $P'$ with states in $\Sigma$ gives, for every
state $t \in \Sigma$ and every query $q'$ of $P'$, a probability mass function on pairs of a reply
in $R'(q')$ and a next state in $\Sigma$. The run of a program against a stateful handler $g$ from
a state $t$ is a probability mass function on pairs of a returned value and a final state, defined
by recursion on the program: a return of $y$ gives the point mass at $(y, t)$; a draw from $\mu_i$
continued by $k$ draws $b$ from $\mu_i$ and then runs $k(b)$ from $t$; and a query continued by
$k$ draws a reply $r$ and a next state $t'$ jointly from the mass function that $g$ gives at the
state $t$ and that query, and then runs $k(r)$ from $t'$. Stateful handlers of $P$ and their runs
are defined in the same way.

Then the following hold.
* For every type $\Sigma$, every stateful handler $h'$ of $P'$ with states in $\Sigma$ and every
  state $s \in \Sigma$, the run of $A[S]$ against $h'$ from $s$ is the same probability mass
  function, on pairs of a value in $X$ and a state in $\Sigma$, as the run of $A$ from $s$ against
  the stateful handler of $P$ with states in $\Sigma$ that, at a state $t$ and a query $q$ of $P$,
  gives the run of $S(q)$ against $h'$ from $t$.
* For all natural numbers $B$ and $c$, if $A$ makes at most $B$ queries and every $S(q)$ makes at
  most $c$ queries, then $A[S]$ makes at most $Bc$ queries.
* For every operation $i \in I$ and every map $k$ from $C_i$ to programs over $P$ returning values
  in $X$, if $T$ is the program that draws $b$ from $\mu_i$ and continues with $k(b)$, then $T[S]$
  is the program that draws $b$ from $\mu_i$ and continues with $k(b)[S]$.

Source: derived here, after [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6 (§2.3.3, the composition of two interactive machines and Definition 2.12,
p. 33)][boneh2023cryptography]. -/
theorem oracle_substitution {Smp : SampleFam.{u}} {P P' : PFunctor.{u, u}} {X : Type w}
    (A : (WithSample Smp P).FreeM X) (S : (q : P.A) → (WithSample Smp P').FreeM (P.B q)) :
    (∀ {σ : Type v} (h' : σ → (q' : P'.A) → PMF (P'.B q' × σ)) (s : σ),
      runProbabilisticOracle h' (simulate S A) s =
        runProbabilisticOracle (fun t q => runProbabilisticOracle h' (S q) t) A s) ∧
    (∀ B c : ℕ, OracleBounded B A → (∀ q, OracleBounded c (S q)) →
      OracleBounded (B * c) (simulate S A)) ∧
    (∀ (i : Smp.ι) (k : Smp.B i → (WithSample Smp P).FreeM X),
      simulate S (sampleThen i k) = sampleThen i fun b => simulate S (k b)) :=
  ⟨fun h' s => runProbabilisticOracle_simulate S h' A s,
    fun _ _ hA hS => oracleBounded_simulate hS hA, fun _ _ => rfl⟩

end Cslib.Crypto.Framework
