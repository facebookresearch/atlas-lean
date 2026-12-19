# First absolute moment of a weighted Rademacher sum

Let $k\ge 1$ be an integer and $v=(v_1,\ldots,v_k)\in\mathbb R^k$, including the zero vector. For independent signs $\varepsilon_j$ with equal probabilities of $1$ and $-1$,

$$
\left(\sum_{j=1}^k v_j^2\right)^{1/2}
\le \sqrt{2}\,\mathbb E\left|\sum_{j=1}^k \varepsilon_j v_j\right|.
$$

## Depends on

- [Product Rademacher distribution](../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/rademacher-product-distribution.md)

## Proof depends on

- [Second moment of a real Rademacher sum](../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/sum-rademacher-sq-real.md)
- [Variance as mean square minus squared mean](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-variance-eq-expect-sq-sub-sq.md)
- [Fourier coefficients as averages](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-fourier-coeff-eq-expect.md)
- [Variance in terms of Fourier coefficients](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-variance-eq-sum-sq.md)
- [Influence of a coordinate](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-influence.md)
- [Total influence on the Boolean cube](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-total-influence.md)
- [Total influence in Fourier form](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-total-influence-eq-sum-card-mul-sq.md)

## Sources

- F. Bach, [*Learning Theory from First Principles*](https://www.di.ens.fr/~fbach/ltfp_book.pdf), MIT Press (2024), author PDF dated 26 May 2025, p. 386, first-moment inequality in the proof of Lemma 13.1.
- For the unit-vector bound and its Fourier proof, A. De, I. Diakonikolas and R. A. Servedio, [*A Robust Khintchine Inequality, and Algorithms for Computing Optimal Constants in Fourier Analysis and High-Dimensional Geometry*](https://www.cs.columbia.edu/~rocco/Public/dds-khintchine-journal.pdf), SIAM Journal on Discrete Mathematics 30 (2016), author copy, Definition 1.6 and Theorem 1.7, p. 4, and §3.1, Fact 3.3 and Lemma 3.4, pp. 9 to 10.
