# Dirichlet equation for absorption probabilities

Let $P$ be a stochastic matrix on a finite nonempty set $S$, labelled
$0,\ldots,M$. Let $\mathbb P_x$ be the [canonical path law](../../construction-of-markov-chains/markov-chain-measure.md)
of the [Markov chain](is-finite-markov-chain.md) with transition matrix $P$
started at $x$, and let $X_n$ be its state at integer time $n\ge 0$.
For $A\subseteq S$, set $T=\inf\{n\ge 0:X_n\in A\}$, with
$\inf\varnothing=\infty$. Assume that $T$ is finite almost surely from
every state (so $A\ne\varnothing$).
For any $B\subseteq A$, the probability $h(x)=\mathbb P_x(T<\infty,\ X_T\in B)$
that the **first** state visited in $A$ belongs to $B$ is the unique
function $h:S\to\mathbb R$ satisfying

$$h(x)=\sum_{y\in S}P(x,y)h(y)\quad(x\notin A),\qquad
h(a)=\mathbf 1_B(a)\quad(a\in A).$$

The absorption case is when $A$ is closed, meaning no transition leaves
$A$. Closedness is not required. Harmonicity is not imposed on $A$:
even when $A$ is closed, the chain may move from $B$ to $A\setminus B$
after entry. For $A=S$, $h=\mathbf 1_B$;
for $B=\varnothing$ or $B=A$, $h$ is respectively constant zero or one.

## Informally uses

- [Geometric tail of the absorption time](geometric-tail-of-the-absorption-time.md): the geometric tail of the entry time.
- [Discrete Dynkin martingale](../../markov-and-strong-markov-properties/martingale-dynkin.md): the Dynkin martingale.
- [Optional stopping at bounded stopping times](../../../martingales/optional-stopping-theorem/expected-stopped-value-eq.md): optional stopping.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), [Proposition 9.1, p. 117](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=133), proves existence and uniqueness for arbitrary boundary values on a finite irreducible chain, using the first visit from time zero. Here the boundary values are $\mathbf 1_B$, and only the matrix with replaced boundary rows is required to be irreducible.
- R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), [Exercise 5.2.7, p. 280](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=288). Take its two disjoint targets to be $B$ and $A\setminus B$. Entry in $B$ is a visit to $B$ before a visit to $A\setminus B$, with a missing visit at time $\infty$. The exercise asks for uniqueness; the argument above uses the finite-chain assumptions.
- [Example 5.3.9 and Theorem 5.3.10, pp. 285–286](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=293) work out the two-endpoint exit probabilities of a birth–death chain started between the endpoints. This is a special case of the first-entry calculation (stop the chain at its endpoints), not the general finite-chain theorem.
