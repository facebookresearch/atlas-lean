# The planted clique detection conjecture

For $n\ge1$ and $1\le k\le n$ let $\mathcal G(n,1/2)$ be the uniform distribution on graphs with vertex set $\{1,\dots,n\}$, and let $\mathcal G(n,1/2,k)$ be the distribution of the [planted-clique graph](../../../GraphTheory/random-graphs/planted-clique/planted-clique-model.md) $G(n,1/2,S)$ for a set $S$ drawn uniformly among the $k$-subsets of $\{1,\dots,n\}$. An *efficient algorithm* is a probabilistic algorithm that receives the adjacency matrix of a graph on $n$ vertices and the number $k$ in unary, and halts after at most $p(n)$ steps for a polynomial $p$, as for the class [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md); probabilities are taken over the graph and the random bits.

**Conjecture.** Let $0<\beta<1/2$ and $k(n)=\lfloor n^\beta\rfloor$. For every efficient algorithm $T$ with output in $\{0,1\}$,

$$
\liminf_{n\to\infty}\ \Bigl|\Pr_{G\sim\mathcal G(n,1/2,k(n))}\bigl[T(G,k(n))=1\bigr]-\Pr_{G\sim\mathcal G(n,1/2)}\bigl[T(G,k(n))=1\bigr]\Bigr|=0 .
$$

The quantity inside the limit is the advantage of $T$, which is $|1-\varepsilon_+-\varepsilon_-|$ for the [false-positive and false-negative probabilities](../../../GraphTheory/random-graphs/data-for-planted-clique-experiments/detection-errors.md) $\varepsilon_+$ and $\varepsilon_-$ of $T$ for the uniform prior. That is, no efficient test distinguishes the planted graph from a uniform random graph with an advantage bounded away from $0$ for all large $n$. Without the restriction to efficient tests the two distributions are [distinguished in quasi-polynomial time](quasi-polynomial-detection-of-a-planted-clique.md).

## Depends on

- [Planted clique model, search and detection problems](../../../GraphTheory/random-graphs/planted-clique/planted-clique-model.md)
- [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md), for probabilistic polynomial-time algorithms.
- [Detection errors](../../../GraphTheory/random-graphs/data-for-planted-clique-experiments/detection-errors.md)

## Expansion

- Find a refereed source that states the conjecture in this form, and compare its notion of advantage.

## Remarks

The source's claims beyond the statement above. Barak, Hopkins, Kelner, Kothari, Moitra and Potechin note that, despite intense effort, the best polynomial-time algorithms only work for cliques of size ε√n, that lower bounds for planted clique are unlikely to follow from conjectured separations such as P ≠ NP because it is an average-case problem, and that the best evidence for its difficulty comes from limitations of particular classes of algorithms; they prove a nearly tight n^{1/2−o(1)} lower bound, with high probability over the random graph, on the value of the degree-d sum-of-squares relaxation for the clique problem when d = o(log n). Their bound is the page [Barak et al.: nearly tight SoS lower bound for planted clique via pseudocalibration](../../../Logic/proof-theory/proof-complexity/sum-of-squares-lower-bounds-and-pseudocalibration/bhkkmp-planted-clique.md); another lower bound for a restricted class of tests is [low-degree hardness of planted clique below the square root](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/planted-clique-low-degree-hardness.md). Lower bounds for restricted classes of algorithms are not lower bounds against every efficient algorithm.

## Sources

- B. Barak, S. B. Hopkins, J. Kelner, P. K. Kothari, A. Moitra and A. Potechin, "A nearly tight sum-of-squares lower bound for the planted clique problem", preprint (2016), abstract and introduction. <https://arxiv.org/abs/1604.03084>
- The precise form is defined here.
