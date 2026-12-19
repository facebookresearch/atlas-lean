# Distinct-particle pair measure for the stochastic coalescent

**Definition (Norris, Section 4, proof of Theorem 4.1).** Let $E=(0,\infty)$, let $N\ge 1$ be an integer, and let $\mu=N^{-1}\sum_{i=1}^m\delta_{x_i}$ be the empirical measure of particles with masses $x_i\in E$, where $\delta_x$ is unit mass at $x$. The normalized ordered-pair measure of distinct particles is

$$
\mu^{(N)}=N^{-2}\sum_{i\ne j}\delta_{(x_i,x_j)}.
$$

For Borel sets $A,A'\subseteq E$, this is equivalently

$$
\mu^{(N)}(A\times A')=\mu(A)\mu(A')-N^{-1}\mu(A\cap A').
$$

The correction excludes a particle paired with itself, not two distinct particles with the same mass.

## Sources

- J. R. Norris, *Smoluchowski's coagulation equation: uniqueness, nonuniqueness and a hydrodynamic limit for the stochastic coalescent*, Annals of Applied Probability 9 (1999), 78–109, §4, proof of Theorem 4.1, definition of $\mu^{(n)}$ (arXiv:math/9801145v1, p. 19), <https://doi.org/10.1214/aoap/1029962598>.
