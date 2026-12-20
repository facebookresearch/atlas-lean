# Geometric return tail for a finite irreducible Markov chain

Let $P$ be the stochastic transition matrix of a Markov chain $(X_n)_{n\geq 0}$ on a finite nonempty state set $S$. Assume irreducibility: for each $x,y\in S$ there is a positive integer $j$ with $P^j(x,y)>0$. For $y\in S$ write $H_y=\inf\{n\geq 0:X_n=y\}$ and $R_y=\inf\{n\geq 1:X_n=y\}$, with the infimum of the empty set equal to $\infty$. There are $L\geq 1$ and $0<\varepsilon<1$, independent of the starting law and of $y$, common to all realizations with this transition matrix, such that for every starting probability law $\nu$ and integer $k\geq 0$,

$$\mathbb P_\nu(H_y>kL)\leq\mathbb P_\nu(R_y>kL)\leq(1-\varepsilon)^k.$$

In particular both times are almost surely finite and have finite second moment. Under $\mathbb P_y$ the positive-time convention makes $R_y$ the first return to $y$, even though $H_y=0$.

## Expansion

Statement prerequisites:

- [Finite-state Markov chain with a given transition matrix](../../stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Irreducible stochastic matrix](../../stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)

Proof prerequisites:

- [Finite Markov chains satisfy the general Markov property](../../stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/to-is-markov-chain.md)
- [Chapman–Kolmogorov equations, conditional form](../../chapman-kolmogorov-equations/cond-exp-indicator-eq.md)

## Proof

For every ordered pair $(x,y)$ choose $1\leq j(x,y)$ with $P^{j(x,y)}(x,y)>0$. The maximum of these choices is a finite $L$. Take $\varepsilon$ to be half the minimum of their positive entries, so $0<\varepsilon<1$.

Fix a time $m$. The finite-chain Markov property and conditional Chapman–Kolmogorov give $\mathbb P_\nu(X_{m+j}=y\mid\mathcal F_m)=P^j(X_m,y)$ for each $j\geq 1$: composition of kernels on $S$ is matrix multiplication. On the event $\{X_m=x\}$, use the fixed $j(x,y)\leq L$. Being at $y$ at that time implies a visit in the next $L$ steps. Partitioning over the finitely many current states shows that the conditional probability of a visit in that block is at least $\varepsilon$, not counting the current time.

Condition on the past at time $kL$ on the event $\{R_y>kL\}$. By the Markov property the conditional probability of missing $y$ on all of the next $L$ steps is at most $1-\varepsilon$. Multiply by the indicator of the event and take expectations. Starting with the bound $1$ at $k=0$ gives the asserted geometric bound. The inequality for $H_y$ follows from $H_y\leq R_y$. The bound tends to zero and also implies $\sum_{n\geq 0}(2n+1)\mathbb P_\nu(R_y>n)<\infty$ by grouping into blocks. For an integer-valued time this sum equals its second moment by summing consecutive differences of squares. The same conclusions hold for $H_y$.

## Remarks

The source's claims beyond the statement above. Levin and Peres, proof of Lemma 1.13: by irreducibility there are an integer $r > 0$ and a real $\varepsilon > 0$ such that every pair of states $z, w \in \mathcal X$ has some $j \le r$ with $P^j(z, w) > \varepsilon$; and, in (1.18), applying (1.17) repeatedly gives $\mathbf P_x\{\tau_y^+ > kr\} \le (1 - \varepsilon)^k$.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, second edition, AMS (2017), [§1.5.2, Lemma 1.13, equations (1.17)–(1.18), pp. 10–11](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=26), for the uniform geometric block bound from a specified state. The arbitrary starting law and second-moment bounds are explicit here. Summing with the differences of squares gives the second-moment consequence.
