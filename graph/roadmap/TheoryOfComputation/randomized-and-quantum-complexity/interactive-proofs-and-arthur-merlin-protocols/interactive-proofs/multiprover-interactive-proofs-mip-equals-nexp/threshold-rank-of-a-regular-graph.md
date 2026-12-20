# Threshold rank of a regular graph

Let $G$ be a finite undirected regular graph on $n\ge 1$ vertices. Allow nonnegative edge weights and self-loops, and suppose the common weighted degree is positive. Write $P$ for the walk matrix: $P_{ij}$ is the probability of going from vertex $i$ to vertex $j$ in one step, with incident edges sampled in proportion to their weights. Thus $P$ is a real symmetric stochastic matrix.

Let $\lambda_1,\ldots,\lambda_n$ be the eigenvalues of $P$, repeated according to their algebraic multiplicities. For a real threshold $0\le \tau<1$, the **threshold rank** is

$$
\operatorname{rank}_{\tau}(G)=\bigl|\{i\in\{1,\ldots,n\}:|\lambda_i|>\tau\}\bigr|.
$$

The count includes both signs and excludes equality at either endpoint $\pm\tau$.

## Depends on

- [The row conditions for a stochastic matrix](../../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/stochastic-and-doubly-stochastic-matrices/testing-row-stochasticity-by-row-sums/the-row-conditions-for-a-stochastic-matrix.md) for the transition probabilities.
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) for the eigenvalues of the walk operator, here listed with multiplicities.
- [Cardinality of a finite set](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md) for the count of qualifying indices.

## Sources

- Sanjeev Arora, Boaz Barak and David Steurer, [*Subexponential Algorithms for Unique Games and Related Problems*](https://www.boazbarak.org/Papers/ssesubexp.pdf), author version of 8 April 2010, §1.2, p. 4, for the strict absolute threshold and multiplicities, and §1.4, p. 6, for the walk matrix and graph conventions.
- Sanjeev Arora, Boaz Barak and David Steurer, [*Subexponential Algorithms for Unique Games and Related Problems*](https://www.dsteurer.org/paper/subexpug.pdf), author version of 14 April 2010, listed on [Steurer's publications page](https://www.dsteurer.org/) as the FOCS 2010 paper, §1.2, p. 4 and §1.4, p. 6, with the same conventions.
- Sanjeev Arora, Boaz Barak and David Steurer, *Subexponential Algorithms for Unique Games and Related Problems*, *Proceedings of the 51st IEEE Symposium on Foundations of Computer Science (FOCS 2010)* (not read; unverified).
