# Brackets add generalized eigenvalues of the action of a Lie algebra element

Let $R$ be a commutative ring, $L$ a Lie algebra over $R$ and $M$ a Lie module over $L$, that is, an $R$-module with an $R$-bilinear action $(x, m) \mapsto [x, m]$ of $L$ satisfying $[[x, y], m] = [x, [y, m]] - [y, [x, m]]$. For $x \in L$ and $\chi \in R$ let $M^{(\chi)}_x$ be the generalized eigenspace of the action of $x$ on $M$ at $\chi$: the elements $m$ with $(\rho_x - \chi)^k m = 0$ for some $k \ge 0$, where $\rho_x(m) = [x, m]$. Write $L^{(\chi)}_x$ for the same subspace of $L$ acting on itself by the bracket. If $y \in L^{(\chi_1)}_x$ and $m \in M^{(\chi_2)}_x$, then

$$
[y, m] \in M^{(\chi_1 + \chi_2)}_x.
$$

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieModule.lie_mem_maxGenEigenspace_toEnd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Weights/Basic.lean#L140 "LieModule.lie_mem_maxGenEigenspace_toEnd").
