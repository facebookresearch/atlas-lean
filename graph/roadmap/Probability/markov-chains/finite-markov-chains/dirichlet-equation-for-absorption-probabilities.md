# Dirichlet equation for absorption probabilities

Let $P$ be a stochastic matrix on a finite nonempty set $S$ (in Lean, $\{0,\dots,M\}$) and let
$\mathbb P_x$ be the [law on path space](../construction-of-markov-chains/markov-chain-measure.md) of its [Markov chain](is-finite-markov-chain.md) started at $x$. Let $A$ be
a set of states and assume that the first entry time
$T=\inf\{n\ge 0:X_n\in A\}$, with $\inf\varnothing=\infty$, is finite almost surely from every state.
For any $B\subseteq A$, the probability $h(x)=\mathbb P_x(X_T\in B)$
that the **first** state visited in $A$ belongs to $B$ is the unique
function $h:S\to\mathbb R$ satisfying

$$h(x)=\sum_{y\in S}P(x,y)h(y)\quad(x\notin A),\qquad
h(a)=\mathbf 1_B(a)\quad(a\in A).$$

Harmonicity is not imposed on $A$, and $A$ need not be closed: for example, the chain may move
from $B$ to $A\setminus B$ after entry.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), [Proposition 9.1, p. 117](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=133), proves existence and uniqueness for arbitrary boundary values on a finite irreducible chain, using the first visit from time zero.
- R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), [Exercise 5.2.7, p. 280](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=288). Take its two disjoint targets to be $B$ and $A\setminus B$. Entry in $B$ is a visit to $B$ before a visit to $A\setminus B$, with a missing visit at time $\infty$. The exercise asks for the equation and uniqueness when the complement of the two targets is finite and the chain reaches them with positive probability from every state outside them; the statement above is the finite-chain case.
