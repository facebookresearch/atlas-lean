# Rosenthal's inequality

Rosenthal's inequality bounds, above and below up to constants depending only on p, the p-th moment of a sum of independent centred variables by the larger of the sum of p-th moments and the variance raised to p/2.

**Theorem (Rosenthal).** For every $p\ge2$ there are constants $0<c_p\le C_p<\infty$ such that for all $n\ge1$ and all independent real random variables $X_1,\dots,X_n$ with $EX_i=0$ and $E|X_i|^p<\infty$,

$$
c_p\max\Big(\sum_{i=1}^nE|X_i|^p,\Big(\sum_{i=1}^nEX_i^2\Big)^{p/2}\Big)\le E\Big|\sum_{i=1}^nX_i\Big|^p\le C_p\max\Big(\sum_{i=1}^nE|X_i|^p,\Big(\sum_{i=1}^nEX_i^2\Big)^{p/2}\Big).
$$

For the best constants, Johnson, Schechtman and Zinn showed that $C_p^{1/p}$ is of exact order $p/\log p$ as $p\to\infty$ (the $L^p$-norm form of the inequality).

## Expansion

The lower bound combines $E|\sum X_i|^p\ge(E(\sum X_i)^2)^{p/2}$ with the symmetrization bound $E|\sum X_i|^p\ge c\sum E|X_i|^p$. The upper bound follows from the Marcinkiewicz-Zygmund square-function inequality together with a decoupling estimate for $E(\sum X_i^2)^{p/2}$, or from the Hoffmann-Jørgensen inequality applied to truncated sums. Pages needed: symmetrization and the Marcinkiewicz-Zygmund inequality.

## Depends on

- [Marcinkiewicz-Zygmund inequality](marcinkiewicz-zygmund-inequality.md)

## Proof depends on

- [Marcinkiewicz-Zygmund inequality](marcinkiewicz-zygmund-inequality.md)

## Sources

- H. P. Rosenthal, On the subspaces of L^p (p > 2) spanned by sequences of independent random variables, Israel Journal of Mathematics 8 (1970), 273-303, main moment inequality, <https://doi.org/10.1007/BF02771562>
- W. B. Johnson, G. Schechtman and J. Zinn, Best constants in moment inequalities for linear combinations of independent and exchangeable random variables, Annals of Probability 13(1) (1985), 234-253, main theorem on the order of the best constants, <https://doi.org/10.1214/aop/1176993078>
