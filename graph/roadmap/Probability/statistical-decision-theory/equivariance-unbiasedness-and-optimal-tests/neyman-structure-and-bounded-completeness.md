# Neyman structure and bounded completeness

Every similar test has conditional size $\alpha$ given a sufficient statistic, called Neyman structure, exactly when the statistic is boundedly complete on the boundary of the hypotheses.

**Theorem (Neyman structure).** Fix $0 < \alpha < 1$. Let $\mathcal{P}_B = \{P_\theta : \theta \in \omega\}$, $\omega \ne \emptyset$, be the family of distributions on the common boundary $\omega$ of a testing problem, let $T$ be a sufficient statistic for $\mathcal{P}_B$, and consider measurable randomized tests $\phi : \mathcal{X} \to [0, 1]$. A test $\phi$ is similar of size $\alpha$ on $\omega$ if $\mathbb{E}_\theta \phi = \alpha$ for all $\theta \in \omega$, and has Neyman structure with respect to $T$ if

$$
\mathbb{E}[\phi(X) \mid T] = \alpha \quad P_\theta\text{-almost surely for all } \theta \in \omega .
$$

Then every test similar of size $\alpha$ on $\omega$ has Neyman structure with respect to $T$ if and only if the family $\{P_\theta^T : \theta \in \omega\}$ of distributions of $T$ is boundedly complete, that is, $\mathbb{E}_\theta h(T) = 0$ for all $\theta \in \omega$ with $h$ bounded implies $h(T) = 0$ $P_\theta$-almost surely for all $\theta \in \omega$.

## Expansion

The node needs conditional expectation given a sufficient statistic, which does not depend on $\theta$ by sufficiency; the 'if' direction applies bounded completeness to $h(T) = \mathbb{E}[\phi \mid T] - \alpha$, which is bounded and has mean zero for all $\theta \in \omega$; the 'only if' direction constructs, from a bounded $h$ with $\mathbb{E}_\theta h(T) = 0$ and $h \ne 0$ on a non-null set, the similar test $\phi = \alpha + c\, h(T)$ with $c > 0$ small enough to keep $0 \le \phi \le 1$, which lacks Neyman structure.

## Depends on

- [Complete statistic](../../statistical-estimation/completeness-ancillarity-and-the-lehmann-scheff/is-complete-statistic.md)
- [Sufficient sub-σ-algebra](../../statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient.md)

## Proof depends on

- [Complete statistic](../../statistical-estimation/completeness-ancillarity-and-the-lehmann-scheff/is-complete-statistic.md)
- [Sufficient sub-σ-algebra](../../statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient.md)

## Sources

- E. L. Lehmann and J. P. Romano, "Testing Statistical Hypotheses", *Springer*, 2005, Theorem 4.3.2, <https://doi.org/10.1007/0-387-27605-X>.
- E. L. Lehmann and H. Scheffe, "Completeness, similar regions, and unbiased estimation. Part I", *Sankhya*, 1950, Section 3 (reprinted in Selected Works of E. L. Lehmann (Springer, 2012)), <https://doi.org/10.1007/978-1-4614-1412-4_23>.
