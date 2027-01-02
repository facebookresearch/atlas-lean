# Unitarity of a diagonal matrix

Let $I$ be a finite index set with decidable equality and $R$ a semiring with an additive
involution $x \mapsto x^*$ satisfying $(xy)^* = y^*x^*$. For a family $d : I \to R$, let
$D = \operatorname{diag}(d)$ and write $D^*$ for the transpose of $D$ with the involution
applied to each entry. Then

$$
D^*D = DD^* = 1 \quad\Longleftrightarrow\quad
\text{for every } i \in I,\quad d_i^* d_i = d_i d_i^* = 1.
$$

On the left, $1$ denotes the identity matrix. If $I$ is empty, both sides hold vacuously.

## Sources

- Mathlib, `Mathlib.LinearAlgebra.UnitaryGroup`, `Matrix.diagonal_mem_unitary`;
  `Mathlib.Algebra.Star.Unitary`, `Unitary.mem_iff` and `Pi.mem_unitary_iff`.
