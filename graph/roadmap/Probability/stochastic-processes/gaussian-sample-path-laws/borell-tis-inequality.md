# Borell-TIS inequality

The supremum of a separable bounded centered Gaussian process concentrates around its mean with Gaussian tails governed only by the largest variance.

**Theorem (Borell–TIS inequality).** Let $T$ be a nonempty countable set (or, more generally, let $X$ be separable, so that $\sup_{t\in T}X_t=\sup_{t\in T_0}X_t$ almost surely for some countable $T_0\subseteq T$), and let $(X_t)_{t\in T}$ be a centered Gaussian process such that $\sup_{t\in T}X_t$ is almost surely finite. Then $\sigma_T^2=\sup_{t\in T}\mathbb E[X_t^2]$ is finite, $\mathbb E\sup_{t\in T}X_t$ is finite, and, if $\sigma_T>0$, for every $u>0$

$$\Pr\Bigl(\sup_{t\in T}X_t-\mathbb E\sup_{t\in T}X_t>u\Bigr)\le e^{-u^2/(2\sigma_T^2)},\qquad \Pr\Bigl(\sup_{t\in T}X_t-\mathbb E\sup_{t\in T}X_t<-u\Bigr)\le e^{-u^2/(2\sigma_T^2)} .$$

If $\sigma_T=0$, then $X_t=0$ almost surely for every $t$ and both probabilities vanish.

## Expansion

Reduce to finite index sets by monotone convergence over an increasing sequence of finite subsets. For finite T, write the vector as a linear image of a standard Gaussian vector and note that the supremum is a Lipschitz function with constant sigma_T. Apply Gaussian concentration for Lipschitz functions, derived from the Gaussian isoperimetric inequality or the Gaussian log-Sobolev inequality. Finiteness of the mean follows by applying the median version first.

## Depends on

- [Canonical distance of a process](../../high-dimensional-probability/generic-chaining-and-gaussian-processes/canonical-dist.md)

## Proof depends on

- [Concentration of Lipschitz functions of Gaussian variables](../../concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md)

## Sources

- C. Borell, The Brunn-Minkowski inequality in Gauss space, Inventiones Mathematicae 30 (1975), 207-216, <https://doi.org/10.1007/BF01425510>.
- R. J. Adler and J. E. Taylor, Random Fields and Geometry, Springer (2007), Chapter 2, Theorem 2.1.1, <https://doi.org/10.1007/978-0-387-48116-6>.
