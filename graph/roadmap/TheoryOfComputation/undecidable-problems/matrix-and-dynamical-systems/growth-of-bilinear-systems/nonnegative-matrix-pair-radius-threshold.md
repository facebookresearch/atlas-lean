# The unit joint spectral radius test for two nonnegative matrices is undecidable

Let $A$ and $B$ be $d\times d$ matrices, where $d\ge 1$ and the entries are nonnegative rationals given as fractions of integers. For $\Sigma=\{A,B\}$, its joint spectral radius is

$$
\rho(\Sigma)=\lim_{t\to\infty}\max_{M_1,\ldots,M_t\in\Sigma}\|M_1\cdots M_t\|^{1/t},
$$

where one may use any induced matrix norm. No algorithm, given $d,A,B$, always halts and decides whether $\rho(\Sigma)\le 1$.

## Proof idea

Blondel and Tsitsiklis reduce emptiness for a probabilistic finite automaton to the matrix test. To the stochastic transition matrices they adjoin $\eta\pi^{T}/c$, where $\pi$ is the initial distribution, $\eta$ is the indicator vector of accepting states, and $0<c<1$ is the rational cutpoint. The resulting set has joint spectral radius at most one exactly when no word is accepted with probability greater than $c$. To pass from a list of matrices to two generators, they place the list on the diagonal of one block matrix and use a cyclic block permutation as the other generator. Both stages use nonnegative rational entries.

## Depends on

- [Joint spectral radius of a finite set of matrices](../boundedness-of-matrix-products/boundedness-of-all-products-of-two-matrices-is.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of emptiness for probabilistic automata](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/emptiness-problem-for-probabilistic-automata.md)
- [Decidability is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md)
- [Decidability pulls back along a many-one reduction](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- V. D. Blondel and J. N. Tsitsiklis, “The boundedness of all products of a pair of matrices is undecidable,” *Systems & Control Letters* 41 (2000), 135–140, [doi:10.1016/S0167-6911(00)00049-9](https://doi.org/10.1016/S0167-6911(00)00049-9). Theorems 1 and 2; see the [authors' conference version](https://mathweb.ucsd.edu/~helton/MTNSHISTORY/CONTENTS/2000PERPIGNAN/CDROM/articles/B13.pdf), §2, for both constructions.
- Vuong Bui, “Growth of bilinear maps III: Decidability,” *Theoretical Computer Science* 1056 (2025), 115515, [doi:10.1016/j.tcs.2025.115515](https://doi.org/10.1016/j.tcs.2025.115515); [arXiv:2201.09850v3](https://arxiv.org/abs/2201.09850v3), §2, opening of the proof of Theorem 1 (the nonnegative pair).
