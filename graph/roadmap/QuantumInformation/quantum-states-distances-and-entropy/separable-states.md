# Separable states

Let $X$ and $Y$ be finite-dimensional complex Euclidean spaces, and write $D(Z)$ for the set of density matrices on a space $Z$. A density matrix $\rho \in D(X \otimes Y)$ is **separable** if there are a finite nonempty indexing set $A$, real numbers $w_a > 0$, and density matrices $\rho'_a \in D(X)$ and $\rho''_a \in D(Y)$ for each $a \in A$, such that

$$
\sum_{a \in A} w_a = 1,
\qquad
\rho = \sum_{a \in A} w_a\,\rho'_a \otimes \rho''_a.
$$

## Depends on

- [Density matrices, pure states and reduced states](density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Tensor products of density matrices](../quantum-foundations/states-and-measurements-on-operator-algebras/density-tensor-product.md)

## Sources

- A. Peres, "Separability criterion for density matrices", *Physical Review Letters* **77** (1996), 1413–1415, Eq. (1) and the following sentence (positive weights summing to one and subsystem density matrices). DOI: [10.1103/PhysRevLett.77.1413](https://doi.org/10.1103/PhysRevLett.77.1413). Author's arXiv copy: <https://arxiv.org/abs/quant-ph/9604005>.
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Definitions 6.1 and 6.2 and Proposition 6.5, statements 1 and 2 (a separable state is a convex combination, indexed by an alphabet, of tensor products of states), with alphabets finite and nonempty (Section 1.1.1). <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
