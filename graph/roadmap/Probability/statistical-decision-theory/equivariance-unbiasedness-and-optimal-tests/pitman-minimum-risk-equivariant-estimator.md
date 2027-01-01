# Pitman's minimum risk equivariant estimator

In a location family in which some equivariant estimator has finite squared-error risk, the location-equivariant estimator with smallest squared-error risk exists and equals the posterior mean under a flat prior, the Pitman estimator.

**Theorem (Pitman).** Let $X = (X_1, \dots, X_n)$ have joint density $f(x_1 - \theta, \dots, x_n - \theta)$ with respect to Lebesgue measure on $\mathbb{R}^n$, $\theta \in \mathbb{R}$, where $f$ is known, and suppose some equivariant estimator has finite risk. An estimator $\delta$ is location equivariant if $\delta(x + c\mathbf{1}) = \delta(x) + c$ for all $x$ and $c \in \mathbb{R}$. Under squared error loss, the equivariant estimator with uniformly minimum risk exists, is unique up to sets of probability zero, and is given, for every $x$ in the set $A = \{x : 0 < \int f(x_1 - u, \dots, x_n - u)\, du < \infty \text{ and } \int |u|\, f(x_1 - u, \dots, x_n - u)\, du < \infty\}$ (which is invariant under $x \mapsto x + c\mathbf{1}$ and has $P_\theta(A) = 1$ for every $\theta$), by

$$
\delta^\ast(x) = \frac{\int_{\mathbb{R}} u\, f(x_1 - u, \dots, x_n - u)\, du}{\int_{\mathbb{R}} f(x_1 - u, \dots, x_n - u)\, du} .
$$

with $\delta^\ast(x) = x_n$ on the complement of $A$ (any equivariant choice there gives the same estimator almost surely). Its risk does not depend on $\theta$.

## Expansion

The node needs: the representation of every equivariant estimator as $\delta(x) = \delta_0(x) - v(y)$ with $\delta_0$ a fixed equivariant estimator and $y = (x_1 - x_n, \dots, x_{n-1} - x_n)$ the maximal invariant; constancy of the risk of equivariant estimators in $\theta$; the minimization of $\mathbb{E}_0[(\delta_0(X) - v(Y))^2 \mid Y]$ by the conditional mean $v^\ast(y) = \mathbb{E}_0[\delta_0(X) \mid Y = y]$; and the computation of this conditional expectation by a change of variables, which yields the displayed ratio of integrals.

## Depends on

- [Sufficient sub-σ-algebra](../../statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient.md)

## Proof depends on

- [Sufficient sub-σ-algebra](../../statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient.md)

## Sources

- E. J. G. Pitman, "The estimation of the location and scale parameters of a continuous population of any given form", *Biometrika*, 1939, Section 3, <https://doi.org/10.2307/2332656>.
- E. L. Lehmann and G. Casella, "Theory of Point Estimation", *Springer*, 1998, Section 3.1, <https://doi.org/10.1007/b98854>.
