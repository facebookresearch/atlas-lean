# The standard basis extracts matrix entries

Let $R$ be a commutative semiring, $I$ a finite index set with decidable equality, and $M$ an $I\times I$ matrix over $R$. Its bilinear form on $R^I$ is

$$
B_M(x,y)=\sum_{a\in I}\sum_{b\in I} x_a M_{ab} y_b.
$$

For $i\in I$, let $e_i\in R^I$ have entry $1$ at $i$ and $0$ elsewhere. Then $B_M(e_i,e_j)=M_{ij}$ for all $i,j\in I$. If $I$ is empty there are no such pairs.

In particular, for a real $n\times n$ matrix $M$ as in Judson, $e_i^{\mathsf T} M e_j=M_{ij}$ for $1\le i,j\le n$.

## Sources

- Thomas W. Judson, [*Abstract Algebra: Theory and Applications*](https://judsonbooks.org/aata-files/aata-20260811.pdf), edition dated 4 August 2026, §12.1, the paragraph before Theorem 12.1.8 and the step (3)$\Rightarrow$(2) of its proof, pp. 151–152.
- Mathlib, [the matrix bilinear form and its values on standard basis vectors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/BilinearForm.lean#L99-L110 "Matrix.toBilin'_single").
