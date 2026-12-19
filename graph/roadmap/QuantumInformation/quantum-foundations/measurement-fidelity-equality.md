# Equality in the measurement bound for fidelity

Let $\rho_0,\rho_1$ be density operators on a nonzero finite-dimensional complex Hilbert space $H$. For an integer $m\ge 1$, let $E_1,\ldots,E_m$ be positive semidefinite operators on $H$ with $\sum_{b=1}^m E_b=I_H$, and write $p_s(b)=\operatorname{tr}(\rho_sE_b)$ for $s\in\{0,1\}$ and $1\le b\le m$. Assume $p_1(b)>0$ for every $b$. Let $U$ be a unitary on $H$ satisfying $U\rho_0^{1/2}\rho_1^{1/2}=(\rho_1^{1/2}\rho_0\rho_1^{1/2})^{1/2}$, where square roots of positive semidefinite operators are their positive semidefinite square roots. Then

$$
\sum_{b=1}^m\sqrt{p_0(b)p_1(b)}\ge\operatorname{tr}\bigl((\rho_0^{1/2}\rho_1\rho_0^{1/2})^{1/2}\bigr).
$$

Equality holds if and only if, for every $1\le b\le m$, there is a real number $\mu_b\ge 0$ such that $U\rho_0^{1/2}E_b^{1/2}=\mu_b\rho_1^{1/2}E_b^{1/2}$.

## Depends on

- [Density matrices, pure states and reduced states](../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

None.

## Sources

- H. Barnum, C. M. Caves, C. A. Fuchs, R. Jozsa and B. Schumacher, "Noncommuting mixed states cannot be broadcast", Physical Review Letters 76 (1996), arXiv:quant-ph/9511010v1, pp. 4–5, Eqs. (4) and (6)–(9).
