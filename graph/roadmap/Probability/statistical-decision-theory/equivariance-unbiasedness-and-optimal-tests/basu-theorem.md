# Basu's theorem

A boundedly complete sufficient statistic is independent of every ancillary statistic, which yields, for example, the independence of the sample mean and sample variance of a normal sample.

**Theorem (Basu).** Let $\mathcal{P} = \{P_\theta : \theta \in \Theta\}$ be a family of distributions of a random element $X$, let $T = T(X)$ be sufficient for $\mathcal{P}$ and boundedly complete, and let $V = V(X)$ be ancillary, meaning that the distribution of $V$ under $P_\theta$ does not depend on $\theta$. Then for every $\theta \in \Theta$, $T$ and $V$ are independent under $P_\theta$:

$$
P_\theta(T \in A,\ V \in B) = P_\theta(T \in A)\, P_\theta(V \in B) \quad \text{for all measurable } A, B .
$$

## Expansion

Fix a measurable set $B$ and let $p_B = P_\theta(V \in B)$, which does not depend on $\theta$ by ancillarity, and $\eta_B(T) = P(V \in B \mid T)$, which does not depend on $\theta$ by sufficiency. Then $\mathbb{E}_\theta[\eta_B(T) - p_B] = 0$ for all $\theta$, and $\eta_B - p_B$ is bounded, so bounded completeness gives $\eta_B(T) = p_B$ almost surely; hence $P_\theta(T \in A, V \in B) = \mathbb{E}_\theta[\mathbf{1}_A(T)\eta_B(T)] = p_B P_\theta(T \in A)$. Formalization needs a version of the conditional probability that is common to all $\theta$, which is what sufficiency provides.

## Depends on

- [Complete statistic](../../statistical-estimation/completeness-ancillarity-and-the-lehmann-scheff/is-complete-statistic.md)
- [Ancillary statistic](../../statistical-estimation/completeness-ancillarity-and-the-lehmann-scheff/is-ancillary.md)
- [Sufficient sub-σ-algebra](../../statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient.md)

## Proof depends on

- [Complete statistic](../../statistical-estimation/completeness-ancillarity-and-the-lehmann-scheff/is-complete-statistic.md)
- [Ancillary statistic](../../statistical-estimation/completeness-ancillarity-and-the-lehmann-scheff/is-ancillary.md)
- [Sufficient sub-σ-algebra](../../statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient.md)

## Sources

- D. Basu, "On statistics independent of a complete sufficient statistic", *Sankhya*, 1955, main theorem (reprinted in Selected Works of Debabrata Basu (Springer, 2011)), <https://doi.org/10.1007/978-1-4419-5825-9_14>.
- E. L. Lehmann and J. P. Romano, "Testing Statistical Hypotheses", *Springer*, 2005, Section 5.1, <https://doi.org/10.1007/0-387-27605-X>.
