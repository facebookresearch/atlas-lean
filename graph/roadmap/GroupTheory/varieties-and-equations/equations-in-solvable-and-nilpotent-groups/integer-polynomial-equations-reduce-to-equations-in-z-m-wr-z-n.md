# Integer polynomial equations reduce to systems of equations in Z^m wr Z^n

Let $G = \mathbb{Z}^m \wr \mathbb{Z}^n$ with $m, n \ge 1$ (the base built from $\mathbb{Z}^m$, the active group $\mathbb{Z}^n$). For every polynomial $f$ in finitely many variables with integer coefficients one can construct in polynomial time a finite system $S_f$ of group equations with coefficients in $G$ such that $f = 0$ has a solution in $\mathbb{Z}$ if and only if $S_f$ has a solution in $G$. Consequently the ring $\mathbb{Z}$ is interpretable in $G$ by Diophantine formulas with coefficients in $G$.

## Depends on

- [Group](../../group-basics/group.md)
- [Restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

The source first shows that the base group, the active group, the subgroups $N^{\Delta^i}$ for the powers of the augmentation ideal $\Delta$ of $\mathbb{Z}A$, and the cyclic subgroups of the active group are definable by equations (Lemmas 5, 6 and 7 and Corollary 2), and then encodes each monomial of $f$ by an element of $\mathbb{Z}A$; a good expansion has pages for these steps.

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, 2026, pp. 1–14, doi:10.1142/S0218196726400096; read as arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>, in the numbering of that version: Section 4, Lemmas 5–7, Corollary 2, Theorem 4.1 and its proof, and Corollary 3.
