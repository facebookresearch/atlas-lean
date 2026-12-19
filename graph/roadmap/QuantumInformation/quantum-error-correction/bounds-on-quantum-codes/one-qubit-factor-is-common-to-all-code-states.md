# A one-qubit factor is common to all code states

Let $n$ be a positive integer, let $\mathcal H_n=(\mathbb C^2)^{\otimes n}$ be the $n$-qubit
[Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md),
with $\mathcal H_0=\mathbb C$, and let $C\subseteq\mathcal H_n$ be a [quantum code](../distance-of-a-quantum-code/n-k-d-quantum-code.md) that
corrects at least one erasure:
all errors on any one known qubit position are
[correctable](../knill-laflamme-conditions/is-correctable.md).
Fix a position $j\in\{1,\ldots,n\}$, and order the tensor factors with that position first.
Suppose there are unit vectors $|\theta_0\rangle\in\mathbb C^2$ and
$|\psi_0\rangle\in\mathcal H_{n-1}$ such that the unit vector
$|\phi_0\rangle=|\theta_0\rangle\otimes|\psi_0\rangle$ belongs to $C$.
Then for every unit vector $|\phi\rangle\in C$ there is a unit vector
$|\psi\rangle\in\mathcal H_{n-1}$ such that

$$
|\phi\rangle=|\theta_0\rangle\otimes|\psi\rangle.
$$

## Depends on

- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Correctable errors on a quantum code](../knill-laflamme-conditions/is-correctable.md)
- [$[[n, k, d]]$ quantum code](../distance-of-a-quantum-code/n-k-d-quantum-code.md)

## Proof depends on

- [Necessity of the Knill–Laflamme conditions](../knill-laflamme-conditions/knill-laflamme-of-is-correctable.md)

## Sources

- M. Grassl, Th. Beth and T. Pellizzari, *Codes for the quantum erasure channel*, arXiv:quant-ph/9610042v2 (1997), read; published as Phys. Rev. A 56 (1997), 33–38, doi:10.1103/PhysRevA.56.33; Section III.C, Theorem 1 and its proof; Section III.A, the erasure-correction conditions.
