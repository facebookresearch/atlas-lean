# A universal division-free Lagrange formula for positive powers

**Lemma (Sokal, Proposition 3.2, equation (3.5)).** Let $g=(g_n)_{n\ge 0}$ be independent indeterminates, and let $\Phi\in\mathbb Z[[g]]$ be the unique series with zero constant term satisfying $\Phi=\sum_{n\ge 0}g_n\Phi^n$. For every integer $\ell\ge 1$,

$$
\Phi^\ell=\sum_{m\ge 1}[\zeta^{m-\ell}]\left(\sum_{n\ge 0}g_n\zeta^n\right)^{m-1}\left(\sum_{n\ge 0}(1-n)g_n\zeta^n\right).
$$

Here $\zeta$ is an auxiliary indeterminate, and $[\zeta^j]$ extracts the coefficient of $\zeta^j$, with value zero for $j<0$. The sum over $m$ is interpreted coefficientwise in $g$: the $m$th summand has only monomials of total $g$-degree $m$.

Sokal compares the coefficient of each monomial $\prod_{n\ge 0}g_n^{k_n}$, where $k$ is finitely supported, with the linked forest coefficient formula (3.4). A contribution requires $\sum_n k_n=m$ and $\sum_n nk_n=m-\ell$; the latter is exactly the forest formula's constraint under the former. Choosing the index $N$ in the last factor uses one of the $k_N$ copies of $g_N$. By the multinomial count of choices in the first $m-1$ factors, its contribution is $(1-N)k_N$ times $(m-1)!/\prod_n k_n!$. Summing over $N$ with $k_N>0$ gives the weight $\sum_n(1-n)k_n=\ell$, so the resulting coefficient is the one in (3.4). When the constraint fails, both coefficients are zero.

## Depends on

- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md), for the universal fixed point.

## Proof depends on

- [Forest coefficients of powers of the universal implicit series](universal-implicit-series-forest-coefficients.md), for the coefficient formula compared with the expansion of the right-hand side.

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* 61A (2009), article B61Ad, final version of 15 July 2009, §3, Proposition 3.2, equations (3.4) and (3.5) and the proof of (3.5), pp. 10–12.
