# Three unit disk coordinates with orthogonal slack coordinates

Let $z_1,z_2,z_3$ be complex numbers with $|z_j|\le 1$ for each $j$. They need not be distinct. Let $e_1,e_2,e_3$ be the standard coordinate vectors in $\mathbb R^3$. For each slot $j\in\{1,2,3\}$, set

$$
U_j=\bigl(\operatorname{Re}z_j,\operatorname{Im}z_j,\sqrt{1-|z_j|^2}\,e_j\bigr)
\in\mathbb R^2\oplus\mathbb R^3.
$$

Use the Euclidean norm $\|v\|_2=(\sum_{r=1}^5 v_r^2)^{1/2}$ on $\mathbb R^5$. Each $U_j$ has norm $1$, and for any two distinct slots $i,j$,

$$
\|U_i-U_j\|_2^2=2\bigl(1-\operatorname{Re}(z_i\overline{z_j})\bigr).
$$

## Depends on

- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Squared norm of a complex number](../../../Analysis/complex-analysis/several-complex-variables/pseudoconvex-domains/squared-norm-of-a-complex-number.md)

## Sources

The unit-vector construction and distance identity are derived here.

- Mathlib, [complex absolute value](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L28-L31), `Complex.instNorm`, for the norm convention only (not read; unverified).
