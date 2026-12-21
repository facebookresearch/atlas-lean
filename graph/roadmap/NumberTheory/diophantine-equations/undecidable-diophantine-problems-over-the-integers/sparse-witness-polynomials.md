# Sparse witness polynomials for Diophantine representations

Let $\delta,\lambda$ be positive integers. Write $h=(h_1,\ldots,h_\delta)$ for the witnesses and $a$ for the input. For a tuple $\alpha=(\alpha_0,\ldots,\alpha_\delta)$ of nonnegative integers, put $|\alpha|=\sum_{j=0}^\delta\alpha_j$. Use the exponents and witness polynomial

$$
N(\alpha)=\sum_{j=0}^\delta \alpha_j(\lambda+1)^j,\qquad
B(h,k)=\sum_{j=1}^\delta h_j k^{(\lambda+1)^j}.
$$

For $|\alpha|\le\lambda$, let $\kappa_\alpha$ be the coefficient of $a^{\alpha_0}\prod_{j=1}^\delta h_j^{\alpha_j}$ in $(1+a+\sum_{j=1}^\delta h_j)^\lambda$. Given integers $\rho_\alpha$ indexed by these tuples, set $\nu=\lambda(\lambda+1)^\delta$ and define

$$
R(a,h)=\sum_{|\alpha|\le\lambda}\rho_\alpha\kappa_\alpha a^{\alpha_0}\prod_{j=1}^\delta h_j^{\alpha_j},\qquad
V(k)=\sum_{|\alpha|\le\lambda}\rho_\alpha k^{\nu-N(\alpha)}.
$$

Write $T_i(a,h)$ for the coefficient of $k^i$ in $V(k)(1+ak+B(h,k))^\lambda$. All polynomial coefficients are integers.

## Depends on

None.

## Proof depends on

None.

## Sources

- Yu. V. Matiyasevich and J. Robinson, [*Two universal 3-quantifier representations of recursively enumerable sets*](https://arxiv.org/pdf/0802.1052v1#page=2), Teoriya Algorifmov i Matematicheskaya Logika, Moscow, 1974, pp. 112–123, read in the English translation arXiv:0802.1052v1, §§1 and 3, pp. 1–3, definition of $B$ and equations (5)–(9).
