# Uniqueness of prepared factors over a separated local ring

Let $(A,\mathfrak m)$ be a commutative local ring with identity and
$\bigcap_{j\ge0}\mathfrak m^j=0$. Suppose a series $g\in A[[X]]$ has two
factorizations $g=P_1u_1=P_2u_2$, where each $u_i$ is a unit of $A[[X]]$ and each
$P_i\in A[X]$ is monic with every coefficient of lower degree in $\mathfrak m$.
Then $P_1=P_2$ and $u_1=u_2$. There is no completeness hypothesis or separate
nonvanishing assumption on the residue of $g$.

## Sources

- Jesse Elliott, *Factoring formal power series over principal ideal domains*, Trans. Amer. Math. Soc. 366 (2014), no. 8, 3997–4019. In [arXiv:1107.4860v4](https://arxiv.org/pdf/1107.4860v4), Theorem 1.3, p. 3, gives uniqueness of both factors under completeness for the filtration. The Mathlib theorem below assumes only separation for the two given factorizations.
- Pinned formal statement: [PowerSeries.IsWeierstrassFactorization.elim](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L793 "PowerSeries.IsWeierstrassFactorization.elim").
