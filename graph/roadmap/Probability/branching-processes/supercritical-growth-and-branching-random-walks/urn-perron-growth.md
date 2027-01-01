# Perron growth of the urn population and its split count

Let $Z(t)=(X(t),N(t))$ be the [urn branching process with a split counter](urn-branching-process.md). Suppose the [urn's mean addition matrix](generalized-polya-urn.md) $A$ is irreducible with Perron root $\lambda_1>0$. Take the positive column $v$ with $v^{\mathsf T}A=\lambda_1 v^{\mathsf T}$ and $\sum_i v_i=1$.

There is a random variable $W$ with $0<W<\infty$ almost surely such that, as $t\to\infty$,

$$
e^{-\lambda_1 t}Z(t)\longrightarrow Ww\quad\text{almost surely},
\qquad w=\begin{pmatrix}v\\ \lambda_1^{-1}\end{pmatrix}.
$$

## Depends on

- [Generalized Pólya urn with random additions](generalized-polya-urn.md)
- [Urn branching process with a split counter](urn-branching-process.md)

## Proof depends on

- [Matrix exponential martingale for the counted urn population](urn-branching-martingale.md)
- [Positive left Perron vector of an irreducible matrix](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/left-perron-vector-of-an-irreducible-matrix.md)
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md)
- [The Perron root is algebraically simple](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/root-multiplicity-charpoly-eq-one.md)
- [Doob's maximal inequality for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/doob-l2-maximal-inequality-right-continuous.md)
- [First Borel–Cantelli lemma](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Expansion

Separate the second-moment estimates for the spectral projections, convergence of the Perron component, positivity of its limit on survival of the active types, and decay of the other components. Use the augmented matrix for the projections, but the original types for the survival test.

## Sources

- S. Janson, [*Functional limit theorems for multitype branching processes and generalized Pólya urns*](https://www2.math.uu.se/~svantejs/papers/sj154_2.pdf), Stochastic Processes and their Applications 110 (2004), 177–245, author's revision of 11 November 2003, §2, pp. 4–6 (irreducibility, nonnegative additions and normalization), Theorem 3.1, pp. 9–10, §9, Lemmas 9.4–9.8, pp. 42–45, and §11, proof of Theorem 3.21, pp. 60–61, especially (11.7) for the counter coordinate.
