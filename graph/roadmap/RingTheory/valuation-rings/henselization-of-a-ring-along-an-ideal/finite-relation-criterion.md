# The finite relation criterion for flatness

Let $A$ be a commutative ring with identity and $M$ an $A$-module. Then $M$ is flat over $A$ if and only if every finite linear relation in $M$ has the following form.

For any integer $n\geq 0$, scalars $a_1,\ldots,a_n\in A$ and elements $x_1,\ldots,x_n\in M$ satisfying $\sum_{i=1}^n a_i x_i=0$, there are an integer $r\geq 0$, elements $y_1,\ldots,y_r\in M$ and scalars $b_{ij}\in A$ such that

$$
x_i=\sum_{j=1}^r b_{ij}y_j\quad(1\leq i\leq n),
\qquad
\sum_{i=1}^n a_i b_{ij}=0\quad(1\leq j\leq r).
$$

Empty sums are zero.

## Sources

- Mathlib, [`Module.Flat.iff_forall_isTrivialRelation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L168 "Module.Flat.iff_forall_isTrivialRelation"), with [`Module.IsTrivialRelation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L74 "Module.IsTrivialRelation").
