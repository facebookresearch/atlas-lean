# Ramsey lower bound at the recursive palette sizes

Let palette sizes $p_0,p_1,p_2,\dots$
grow by the recursion $p_{j+1}=p_j+s_j$, so that step $j$ adds a block of $s_j$ new colors. Then for
every natural number $m$,

$$(R_{p_0}(3)-1)\prod_{j\lt m}(R_{s_j}(3)-1) < R_{p_m}(3),$$

where $R_k(3)$ is the multicolor triangle Ramsey number. Empty palettes and empty blocks are
allowed: they contribute the factor $R_0(3)-1=1$.

## Sources

- D. Conlon and A. Ferber, [*Lower bounds for multicolor Ramsey numbers*](https://arxiv.org/abs/2009.10458v3), arXiv:2009.10458v3, §1, pp. 1–2, who iterate the product bound from four colors in blocks of three. The form with arbitrary first palette and blocks is derived here in the same way.
