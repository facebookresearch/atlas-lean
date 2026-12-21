# Dirichlet equation for absorption probabilities

Let $P$ be a stochastic matrix on a finite nonempty set $S$ and let
$\mathbb P_x$ be the law of its Markov chain started at $x$. Let $A$ be
closed, meaning no transition from $A$ goes outside $A$. Assume that
$T=\inf\{n\ge 0:X_n\in A\}$ is finite almost surely from every state.
For any $B\subseteq A$, the probability $h(x)=\mathbb P_x(X_T\in B)$
that the **first** state visited in $A$ belongs to $B$ is the unique
function $h:S\to\mathbb R$ satisfying

$$h(x)=\sum_{y\in S}P(x,y)h(y)\quad(x\notin A),\qquad
h(a)=\mathbf 1_B(a)\quad(a\in A).$$

Harmonicity is not imposed on $A$: for example, the chain may move
from $B$ to $A\setminus B$ after entry. For $A=S$, $h=\mathbf 1_B$;
for $B=\varnothing$ or $B=A$, $h$ is respectively constant zero or one.

## Depends on

- [Finite-state Markov chain with a given transition matrix](is-finite-markov-chain.md)
- [Canonical Markov chain measure](../../construction-of-markov-chains/markov-chain-measure.md)

## Proof depends on

- [Markov property of the path law](../../markov-and-strong-markov-properties/markov-property-full.md)
- [Maximum principle for a finite Markov chain](nonpos-of-harmonic.md)

## Informally uses

- [Geometric tail of the absorption time](geometric-tail-of-the-absorption-time.md): the direct uniqueness argument below lets $n\to\infty$ in $\mathbb P_x(T>n)$.
- [Discrete Dynkin martingale](../../markov-and-strong-markov-properties/martingale-dynkin.md): in that argument, $d(X_n)$ is a martingale.
- [Optional stopping at bounded stopping times](../../../martingales/optional-stopping-theorem/expected-stopped-value-eq.md): in that argument, the martingale is stopped at $n\wedge T$.

## Proof

For $A=S$ only the boundary values are prescribed. Otherwise $A$ is
nonempty by almost-sure entry. To apply Proposition 9.1 below, replace
the rows indexed by $A$ by the uniform law on $S$. Every outside state
has a positive path to a first point of $A$, and that point can now
reach any state in one step, so the new matrix is irreducible. The
transition product along a history up to and including first entry uses
no replaced row. Consequently both the law of $X_T$ and the harmonic
equations off $A$ are unchanged. The proposition identifies the unique
extension of the boundary values $\mathbf 1_B$ for the new matrix as
$\mathbb E_x[\mathbf 1_B(X_T)]$; this is exactly the stated $h$ for $P$.

One can also see both steps directly with the original matrix. From
$a\in A$, $T=0$ and $X_T=a$. From $x\notin A$, conditioning on $X_1=y$
gives the remaining chance $h(y)$, hence the interior equation.

For uniqueness let $d$ be the difference of two solutions. It is
harmonic off $A$ and zero on $A$. Since $A$ is closed, $Pd=0=d$ on
$A$ as well. Thus the drift in the discrete Dynkin martingale vanishes,
and $d(X_n)$ is a martingale. The first visit is a stopping time since
$\{T\le n\}=\bigcup_{j=0}^n\{X_j\in A\}$. Stop at $n\wedge T$:

$$|d(x)|=\left|\mathbb E_x d(X_{n\wedge T})\right|
\le \max_{y\in S}|d(y)|\,\mathbb P_x(T>n).$$

The contribution from $T\le n$ is zero. The geometric tail makes the
right side tend to zero, so the two solutions agree at every $x$.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), [Proposition 9.1, p. 117](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=133), proves existence and uniqueness for arbitrary boundary values on a finite irreducible chain, using the first visit from time zero. Here the boundary values are $\mathbf 1_B$, and only the matrix with replaced boundary rows is required to be irreducible.
- R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), [Exercise 5.2.7, p. 280](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=288). Take its two disjoint targets to be $B$ and $A\setminus B$. Entry in $B$ is a visit to $B$ before a visit to $A\setminus B$, with a missing visit at time $\infty$. The exercise asks for uniqueness; the argument above uses the finite-chain assumptions.
- [Example 5.3.9 and Theorem 5.3.10, pp. 285–286](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=293) work out the two-endpoint exit probabilities of a birth–death chain started between the endpoints. This is a special case of the first-entry calculation (stop the chain at its endpoints), not the general finite-chain theorem.
