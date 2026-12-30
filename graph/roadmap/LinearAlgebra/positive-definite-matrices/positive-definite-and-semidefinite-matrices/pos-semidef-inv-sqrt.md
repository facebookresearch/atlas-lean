# Inverse of the positive semidefinite square root

Let $I$ be a finite index set with decidable equality, possibly empty. Let $A$ be an $I \times I$ positive
semidefinite matrix over $\mathbb K=\mathbb R$ or $\mathbb C$: it is Hermitian and $x^*Ax \ge 0$ for every
$x \in \mathbb K^I$, where $x^*$ denotes conjugate transpose. Use the
[positive semidefinite square root](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md)
and take the [inverse](../../matrix-algebra/invertible-matrices/inv.md) of a singular matrix to be the zero matrix.
Then

$$(\sqrt A)^{-1}=\sqrt{A^{-1}}.$$

## Sources

- The Mathlib Community, *Mathlib*, [`Matrix.PosSemidef.inv_sqrt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Order.lean#L136).
