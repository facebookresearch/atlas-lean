# The planted clique search conjecture

For $n\ge1$ and $1\le k\le n$ let $\mathcal G(n,1/2)$ be the uniform distribution on graphs with vertex set $\{1,\dots,n\}$, and let $\mathcal G(n,1/2,k)$ be the distribution of the [planted-clique graph](../../../GraphTheory/random-graphs/planted-clique/planted-clique-model.md) $G(n,1/2,S)$ for a set $S$ drawn uniformly among the $k$-subsets of $\{1,\dots,n\}$. An *efficient algorithm* is a probabilistic algorithm that receives the adjacency matrix of a graph on $n$ vertices and the number $k$ in unary, and halts after at most $p(n)$ steps for a polynomial $p$, as for the class [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md); probabilities are taken over the graph and the random bits.

**Conjecture.** Let $0<\beta<1/2$ and $k(n)=\lfloor n^\beta\rfloor$. For every efficient algorithm $A$,

$$
\liminf_{n\to\infty}\ \Pr\bigl[A(G,k(n))=S\bigr]=0,
$$

where $S$ is the planted set and $G=G(n,1/2,S)$. The probability here is the [search success probability](../../../GraphTheory/random-graphs/data-for-planted-clique-experiments/search-success.md) of $A$ for the uniform prior. That is, no efficient algorithm finds the planted clique with a probability bounded away from $0$ for all large $n$.

The exponent $\beta$ is fixed. For $k(n)\ge c\sqrt n$ with a constant $c>0$ the planted clique is [found in polynomial time](../../../ComputerScience/randomized-algorithms/planted-clique-recovery/common-neighbor-recovery.md) with probability tending to $1$, so the conjecture concerns only exponents below $1/2$.

## Depends on

- [Planted clique model, search and detection problems](../../../GraphTheory/random-graphs/planted-clique/planted-clique-model.md)
- [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md), for probabilistic polynomial-time algorithms.
- [Search success probability](../../../GraphTheory/random-graphs/data-for-planted-clique-experiments/search-success.md)

## Expansion

- Find a refereed source that states the conjecture in this form, and compare its success criterion, which may ask for probability $1-o(1)$ or allow a set close to $S$.
- A good expansion records the known algorithms and lower bounds for restricted classes of algorithms under Remarks, each with its source.

## Related results

- [Planted clique recovery above every constant multiple of sqrt n](../../../ComputerScience/randomized-algorithms/planted-clique-recovery/common-neighbor-recovery.md)
- [The planted clique detection conjecture](planted-clique-detection-conjecture.md), which implies this one by [the reduction of detection to search](detection-hardness-implies-search-hardness.md).

## Sources

- B. Barak, S. B. Hopkins, J. Kelner, P. K. Kothari, A. Moitra and A. Potechin, "A nearly tight sum-of-squares lower bound for the planted clique problem", preprint (2016), abstract and introduction. <https://arxiv.org/abs/1604.03084> (not read; unverified), for the question.
- The precise form is defined here.
