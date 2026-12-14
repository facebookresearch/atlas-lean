# Peres PPT necessary condition

Let $X$ and $Y$ be finite-dimensional complex Euclidean spaces with fixed bases, and let $T$ be the transpose on $L(X)$ in
the basis of $X$. If $\rho \in D(X \otimes Y)$ is separable, that is, a convex combination of product states, then
$(T \otimes \mathrm{id})(\rho)$ is positive semidefinite. For the two-qubit state
$\lvert \phi^+ \rangle = (\lvert 00 \rangle + \lvert 11 \rangle)/\sqrt 2$, the partial transpose of $\lvert \phi^+ \rangle\langle \phi^+ \rvert$
has eigenvalue $-1/2$, so this state is entangled. The converse of the first statement in dimensions $2 \times 2$ and
$2 \times 3$ is a separate result, not part of this node.

Here $L(Z)$ denotes the space of linear operators on a space $Z$, $D(Z)$ denotes its set of density matrices, and $\mathrm{id}$ denotes the identity map on $L(Y)$. The vectors $\lvert 0 \rangle$ and $\lvert 1 \rangle$ are the computational basis vectors of $\mathbb{C}^2$, and $\lvert i j \rangle = \lvert i \rangle \otimes \lvert j \rangle$ for $i,j \in \{0,1\}$.

Further properties of separable states are collected in [Separable states: convexity, entangled mixed states and Schmidt rank one](remaining-clauses-of-separable-states.md).

## Depends on

- [Density matrices, pure states and reduced states](density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Tensor products of density matrices](../quantum-foundations/states-and-measurements-on-operator-algebras/density-tensor-product.md)
- [Separable states](separable-states.md)
- [Bell basis and maximally entangled states](../quantum-foundations/bell-basis-and-maximally-entangled-states.md)

## Proof depends on

- [Tensor products of density matrices](../quantum-foundations/states-and-measurements-on-operator-algebras/density-tensor-product.md)
- Peres, Eq. (6) and the following paragraph (transposed subsystem density matrices and nonnegative eigenvalues of the partial transpose).
- Watrous, Theorem 6.9, implication from statement 1 to statement 2 with the transpose as the positive map.
- Peres, Eqs. (7)–(8) and the sentence after them (the partial transpose of the Werner state with singlet fraction $x$ has the eigenvalue $(1 - 3x)/4$, which is $-1/2$ for the pure singlet, $x = 1$), with the invariance of these eigenvalues under separate unitary transformations of the two observers' bases (the sentence after Eq. (3), with Eqs. (4)–(5)); a unitary on the second qubit carries the singlet to $\lvert \phi^+ \rangle$.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Theorem 6.9 (Horodecki criterion), implication from statement 1 to statement 2 with the transpose as the positive map. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- A. Peres, "Separability criterion for density matrices", *Physical Review Letters* **77** (1996), 1413–1415, Eqs. (1)–(3), the sentence after Eq. (3) with Eqs. (4)–(5), and Eq. (6) with the following paragraph (separable decomposition, partial transposition, invariance of its eigenvalues under local unitary changes of basis, and its necessary nonnegativity condition); Eqs. (7)–(8) and the sentence after them (the Werner-state eigenvalue $(1 - 3x)/4$). DOI: [10.1103/PhysRevLett.77.1413](https://doi.org/10.1103/PhysRevLett.77.1413). Author's arXiv copy: <https://arxiv.org/abs/quant-ph/9604005>.
