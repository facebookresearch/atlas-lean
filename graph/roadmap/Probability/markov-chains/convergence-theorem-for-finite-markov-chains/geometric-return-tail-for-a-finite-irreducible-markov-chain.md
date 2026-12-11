# Uniform geometric hitting and return tails for a finite irreducible chain

For a finite nonempty irreducible chain there exist a block length $L\ge1$ and $0\lt \varepsilon<1$
that work for all target states $y$, starting laws and realizations of the chain. Let $H$ be the
first visit to $y$ from time zero and $R$ the first visit from time one, with infinity for a
missing visit. For every $k\ge0$, $P(H>kL)\le P(R>kL)\le(1-\varepsilon) ^ k$. Both times are
almost surely finite and have finite second moments.

## Expansion

Statement prerequisites:

- [Finite-state Markov chain with a given transition matrix](../finite-markov-chains/is-finite-markov-chain.md)
- [Irreducible stochastic matrix](../kolmogorov-s-criterion-for-reversibility/is-irreducible.md)

Proof prerequisites:

- [Finite Markov chains satisfy the general Markov property](../finite-markov-chains/to-is-markov-chain.md)
- [Chapman–Kolmogorov equations, conditional form](../chapman-kolmogorov-equations/cond-exp-indicator-eq.md)

## Proof

For every ordered pair $(x,y)$ choose $1\leq j(x,y)$ with $P^{j(x,y)}(x,y)>0$. The maximum of these choices is a finite $L$. Take $\varepsilon$ to be half the minimum of their positive entries, so $0<\varepsilon<1$.

Fix a time $m$. The finite-chain Markov property and conditional Chapman–Kolmogorov give $\mathbb P_\nu(X_{m+j}=y\mid\mathcal F_m)=P^j(X_m,y)$ for each $j\geq 1$: composition of kernels on $S$ is matrix multiplication. On the event $\{X_m=x\}$, use the fixed $j(x,y)\leq L$. Being at $y$ at that time implies a visit in the next $L$ steps. Partitioning over the finitely many current states shows that the conditional probability of a visit in that block is at least $\varepsilon$, not counting the current time.

Condition on the past at time $kL$ on the event $\{R_y>kL\}$. By the Markov property the conditional probability of missing $y$ on all of the next $L$ steps is at most $1-\varepsilon$. Multiply by the indicator of the event and take expectations. Starting with the bound $1$ at $k=0$ gives the asserted geometric bound. The inequality for $H_y$ follows from $H_y\leq R_y$. The bound tends to zero and also implies $\sum_{n\geq 0}(2n+1)\mathbb P_\nu(R_y>n)<\infty$ by grouping into blocks. For an integer-valued time this sum equals its second moment by summing consecutive differences of squares. The same conclusions hold for $H_y$.

## Remarks

The source's claims beyond the statement above. Levin and Peres, proof of Lemma 1.13: "The definition of irreducibility implies that there exist an integer $r > 0$ and a real $\varepsilon > 0$ with the following property: for any states $z, w \in \mathcal X$, there exists a $j \le r$ with $P^j(z, w) > \varepsilon$." and, in (1.18), "Repeated application of (1.17) yields $\mathbf P_x\{\tau_y^+ > kr\} \le (1 - \varepsilon)^k$."

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), [§1.5.2, Lemma 1.13, (1.17)–(1.18), pp. 10–11](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=26), for the uniform block estimate from a specified state. The arbitrary starting law and second-moment bounds are explicit here.
