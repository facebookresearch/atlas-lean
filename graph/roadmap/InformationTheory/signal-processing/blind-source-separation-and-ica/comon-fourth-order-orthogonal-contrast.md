# Comon's orthogonal fourth-order kurtosis contrast

Maximizing the sum of squared fourth-order cumulants over the orthogonal group $O(d)$ uniquely recovers all $d$ whitened ICA sources simultaneously up to permutation and sign whenever at most one source has zero excess kurtosis.

**Theorem (Comon 1994).** Let $Z = Q S$ be a whitened $d$-channel linear ICA mixture ($d \ge 2$, $Q \in O(d)$) with mutually independent zero-mean unit-variance sources $S_1, \dots, S_d$ having finite fourth moments and excess kurtoses $\kappa_j = \kappa_4(S_j)$. Assume that **at most one** index $j$ satisfies $\kappa_j = 0$. For any orthogonal matrix $W = [w_1, \dots, w_d] \in O(d)$, define Comon's orthogonal fourth-order contrast

$$
\Psi_4(W) = \sum_{i=1}^d \bigl(\kappa_4(w_i^{\mathsf{T}} Z)\bigr)^2.
$$

Then

$$
\Psi_4(W) \le \sum_{j=1}^d \kappa_j^2,
$$

with equality if and only if $W^{\mathsf{T}} Q$ is a $d \times d$ signed permutation matrix (equivalently, the columns of $W$ are the columns of $Q$ up to permutation and sign).

**Proof sketch.** Set $U = Q^{\mathsf{T}} W \in O(d)$, so $\sum_{j=1}^d U_{ji}^2 = 1$ for every $i$ and $\sum_{i=1}^d U_{ji}^2 = 1$ for every $j$. By quartic homogeneity and additivity of $\kappa_4$, $\kappa_4(w_i^{\mathsf{T}} Z) = \sum_{j=1}^d U_{ji}^2 (\kappa_j U_{ji}^2)$. By Jensen's inequality (or Cauchy–Schwarz) with probability weights $p_{ji} = U_{ji}^2$,

$$
\bigl(\kappa_4(w_i^{\mathsf{T}} Z)\bigr)^2 \le \sum_{j=1}^d U_{ji}^2 (\kappa_j U_{ji}^2)^2 = \sum_{j=1}^d \kappa_j^2 U_{ji}^6 \le \sum_{j=1}^d \kappa_j^2 U_{ji}^2.
$$

Summing over $i = 1, \dots, d$ gives $\Psi_4(W) \le \sum_{j=1}^d \kappa_j^2 \sum_{i=1}^d U_{ji}^2 = \sum_{j=1}^d \kappa_j^2$. Equality requires $\kappa_j^2 (U_{ji}^2 - U_{ji}^6) = 0$ for all $i, j$; hence every row $j$ with $\kappa_j \ne 0$ has $U_{ji} \in \{-1, 0, 1\}$ and therefore is a signed standard basis vector. Because at most one $\kappa_j = 0$, at least $d - 1$ rows of orthogonal $U$ are distinct signed standard basis vectors, forcing the remaining row (if any) to be the final signed standard basis vector as well.

## Depends on

- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)

## Proof depends on

- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Theorem 16 and Section 3.2, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
