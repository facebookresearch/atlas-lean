# Bases adapted to a finite descending filtration

Let $k$ be a field, $V$ a vector space over $k$ of arbitrary dimension, and $s\ge 0$ an integer. Consider a chain of subspaces

$$
V=V_0\supseteq V_1\supseteq\cdots\supseteq V_s.
$$

There is a basis $E\subseteq V$ such that $E\cap V_j$ is a basis of $V_j$ for every $0\le j\le s$. Such a basis is called adapted to the filtration. Here a basis is a linearly independent spanning set, with only finite linear combinations allowed. The inclusions need not be strict. For $s=0$ any basis of $V$ is adapted.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Submodule](../../../../../Algebra/modules/submodule.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Span of a set of vectors](../../../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

- [Every vector space has a basis](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [Extending a linearly independent set within a larger set](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-linear-indep-on-extension.md)

## Sources

- The adapted basis lemma is derived here. For the conventions in its tensor product application only: the mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Algebra.TensorProduct.tmul_mul_tmul`, `Algebra.TensorProduct.includeLeft_apply`, `Algebra.TensorProduct.includeRight_apply` and `Ideal.map` (not read; unverified).
