# No two-qubit code corrects one erasure

Let $\mathcal H_2=\mathbb C^2$ be the one-qubit
[Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
over the complex numbers.
There is no two-dimensional complex linear subspace $C\subseteq\mathcal H_2\otimes\mathcal H_2$
with the following property: for each $j\in\{1,2\}$, the family of all operators acting on
qubit $j$ and as the identity on the other qubit is
[correctable](../knill-laflamme-conditions/is-correctable.md) on $C$ by a recovery channel
that may depend on $j$.

## Expansion

- The dimension obstruction that a complex linear subspace whose unit vectors share both fixed one-qubit factors has dimension at most one (Grassl, Beth and Pellizzari, Section III.C, journal Theorem 2 and its proof, Theorem 4 in the arXiv version).

## Depends on

- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Correctable errors on a quantum code](../knill-laflamme-conditions/is-correctable.md)
- [A code of distance $d$ corrects $d - 1$ erasures](../distance-of-a-quantum-code/distance-d-code-corrects-d-minus-1-erasures.md)

## Proof depends on

- [A two-qubit subspace has a product state in a basis](two-qubit-subspace-has-a-product-state-in-a-basis.md)
- [A one-qubit factor is common to all code states](one-qubit-factor-is-common-to-all-code-states.md)
- Grassl, Beth and Pellizzari, Section III.C, journal Theorem 2 (arXiv Theorem 4): the dimension obstruction when both one-qubit factors are shared.

## Sources

- M. Grassl, Th. Beth and T. Pellizzari, *Codes for the quantum erasure channel*, Phys. Rev. A 56 (1997), 33–38, doi:10.1103/PhysRevA.56.33, arXiv:quant-ph/9610042; Section III.C, journal Theorem 2 and its proof (Theorem 4 in the arXiv version); Section III.A, the erasure-correction conditions.
