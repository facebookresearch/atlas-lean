# No two-qubit code corrects one erasure

Let $\mathbb C^2$ be the one-qubit
[Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
over the complex numbers.
There is no two-dimensional complex [linear subspace](../../../Algebra/modules/submodule.md) $C\subseteq\mathbb C^2\otimes\mathbb C^2$
with the following property: for each $j\in\{1,2\}$, the family of all operators acting on
qubit $j$ and as the identity on the other qubit is
[correctable](../knill-laflamme-conditions/is-correctable.md) on $C$ by a recovery channel
that may depend on $j$.

## Depends on

- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Correctable errors on a quantum code](../knill-laflamme-conditions/is-correctable.md)
- [Submodule](../../../Algebra/modules/submodule.md)

## Proof depends on

- [A two-qubit subspace has a product state in a basis](two-qubit-subspace-has-a-product-state-in-a-basis.md)
- [A one-qubit factor is common to all code states](one-qubit-factor-is-common-to-all-code-states.md)

## Sources

- M. Grassl, Th. Beth and T. Pellizzari, *Codes for the quantum erasure channel*, arXiv:quant-ph/9610042v2 (1997), read; published as Phys. Rev. A 56 (1997), 33–38, doi:10.1103/PhysRevA.56.33; Section III.C, Theorem 4 and its proof; Section III.A, the erasure-correction conditions.
