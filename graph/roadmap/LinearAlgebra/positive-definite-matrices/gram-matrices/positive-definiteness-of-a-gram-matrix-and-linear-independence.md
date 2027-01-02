# Positive definiteness of a Gram matrix and linear independence

Let $E$ be an inner product space over a real or complex scalar field $\mathbb K$ (`RCLike`), with the inner product linear in its second argument. For a family $(v_i)_{i\in I}$ in $E$, let $G$ be its [Gram matrix](recording-pairwise-inner-products.md), with $G_{ij}=\langle v_i,v_j\rangle$.

Then $G$ is positive definite if and only if the family is linearly independent over $\mathbb K$.

The index set $I$ need not be finite. Positive definiteness means that $G$ is Hermitian and that for every nonzero finitely supported family of scalars $(c_i)_{i\in I}$,

$$
\sum_{i,j\in\operatorname{supp}(c)}\overline{c_i}\,G_{ij}\,c_j>0.
$$

Source: Mathlib, [`Matrix.posDef_gram_iff_linearIndependent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/GramMatrix.lean#L116-L118 "Matrix.posDef_gram_iff_linearIndependent").
