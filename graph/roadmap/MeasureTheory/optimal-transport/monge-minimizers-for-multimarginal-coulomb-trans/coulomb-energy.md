# Coulomb Energy

The total Coulomb cost of a transport plan.

Let $N$ and $d$ be natural numbers and let $\gamma$ be a Borel measure on $(\mathbb R^d)^N$. The Coulomb energy of $\gamma$ is the integral, with values in $[0,\infty]$,

$$
\int_{(\mathbb R^d)^N}\sum_{1\le j<k\le N}\frac{1}{|x_j-x_k|}\,d\gamma(x_1,\ldots,x_N),
$$

where $|\cdot|$ is the Euclidean norm. A coincident pair contributes $+\infty$, and the empty sum is zero for $N\le 1$. For $d=3$ and a probability measure that is invariant under permutations of the $N$ positions, this is the Coulomb expectation of an $N$-particle law.

## Sources

- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, "Improved Lieb-Oxford bound on the indirect and exchange energies", Letters in Mathematical Physics 112, article 92 (2022), doi:10.1007/s11005-022-01584-5, arXiv:2203.12473v3, §1, p. 2, first term of (2), for the particle law.
