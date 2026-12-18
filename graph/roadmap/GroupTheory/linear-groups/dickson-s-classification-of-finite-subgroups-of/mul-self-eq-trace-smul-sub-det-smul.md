# Cayley–Hamilton for $2 \times 2$ matrices

Every $x \in M_2(F)$ satisfies
$x^2 = \operatorname{tr}(x)\, x - \det(x)\, 1$. This is Mathlib's Cayley–Hamilton theorem
`Matrix.aeval_self_charpoly` with the characteristic polynomial `Matrix.charpoly_fin_two`.
