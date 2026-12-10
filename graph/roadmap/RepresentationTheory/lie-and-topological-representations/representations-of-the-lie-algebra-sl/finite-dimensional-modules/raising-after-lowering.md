# Raising after repeated lowering on the kernel of $E$

Let $V$ be a finite-dimensional complex $\mathfrak{sl}_2$-module with standard operators $E,F,H$. If $Ev=0$ and $j\ge 1$ is an integer, then

$$
EF^jv=jF^{j-1}\bigl(H-(j-1)I\bigr)v,\qquad
E^jF^jv=j!\prod_{r=0}^{j-1}(H-rI)v,
$$

where $I$ is the identity on $V$.

## Depends on

- [A representation of the complex Lie algebra $\mathfrak{sl}_2$ in three operators](the-three-operators.md)

## Remarks

For a primitive eigenvector of weight $\lambda$, the first identity specializes to $EF^jv=j(\lambda-j+1)F^{j-1}v$. The pinned [`IsSl2Triple.HasPrimitiveVectorWith.lie_e_pow_succ_toEnd_f`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Sl2.lean#L165 "IsSl2Triple.HasPrimitiveVectorWith.lie_e_pow_succ_toEnd_f") gives this eigenvector version for a general distinguished triple; the displayed operator polynomial does not assume that $v$ is an eigenvector.

## Sources

- Pavel Etingof, [*Lie groups and Lie algebras*](https://arxiv.org/pdf/2201.09397v6), arXiv:2201.09397v6, §11.4, proof of Theorem 11.16(ii), equation (11.1) and its iteration, p. 64.
