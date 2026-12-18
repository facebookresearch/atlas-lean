# Grigoriev–Karpinski: exponential depth-three lower bound over finite fields

Grigoriev and Karpinski proved that over any fixed finite field, depth-three arithmetic circuits for the determinant need exponential size.

**Theorem (Grigoriev–Karpinski, 1998).** Let $\mathbb{F}_q$ be a fixed finite field. Every depth-three arithmetic circuit over $\mathbb{F}_q$ of the form $\sum_{i=1}^{s} \prod_{j=1}^{d_i} L_{ij}(x)$ with affine linear forms $L_{ij}$ that computes the determinant $\det_n$ of an $n \times n$ matrix of variables (as a polynomial) has $s = 2^{\Omega(n)}$.

## Expansion

Write the circuit as a sum of products of affine forms and consider the rank of each product (the dimension of the span of its linear parts). Products of high rank vanish on most points of $\mathbb{F}_q^{n^2}$ because each affine form is zero with probability $1/q$; products of low rank are functions of few linear forms and have few partial derivatives. The determinant has many linearly independent partial derivatives of every order after restriction to a large subspace, which forces exponentially many summands.

Key unstated prerequisites needed before this node is ready for formalization:

- Depth-three arithmetic circuits as sums of products of affine forms over a finite field.
- Dimension of spaces of partial derivatives of the determinant restricted to affine subspaces.

## Depends on

None.

## Proof depends on

- [Gupta–Kamath–Kayal–Saptharishi: the chasm at depth three](../depth-reduction-and-chasms/gkks-depth-three-chasm.md)

## Sources

- D. Grigoriev and M. Karpinski, "An exponential lower bound for depth 3 arithmetic circuits", Proceedings of the 30th Annual ACM Symposium on Theory of Computing (STOC 1998), 577–582, [doi:10.1145/276698.276872](https://doi.org/10.1145/276698.276872) (main theorem, stated in the abstract and Section 1).
