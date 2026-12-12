# Raz: multilinear formulas for permanent and determinant are superpolynomial

Raz proved that multilinear arithmetic formulas computing the permanent or the determinant must have superpolynomial size, of order n to the power log n.

**Theorem (Raz, 2009).** Let $F$ be any field. An arithmetic formula over $F$ is multilinear if the polynomial computed at every gate is multilinear. Every multilinear formula over $F$ computing the permanent $\mathrm{per}_n$ or the determinant $\det_n$ of an $n \times n$ matrix of distinct variables has size $n^{\Omega(\log n)}$.

## Expansion

Partition the variables randomly into two halves $Y, Z$ and consider the partial-derivative matrix whose rank measures how far a polynomial is from being a product across the partition. Raz shows every multilinear formula of size $s$ can be written as a sum of $s^{O(1)}$ log-product polynomials, each of which has rank exponentially smaller than full under a random partition with high probability. The permanent and determinant, after a random restriction to a structured partition, have full rank.

Key unstated prerequisites needed before this node is ready for formalization:

- Partial-derivative matrices of polynomials with respect to a partition of the variables.
- Structure theorem decomposing multilinear formulas into sums of log-product polynomials.

## Depends on

- [Valiant's VP versus VNP conjecture](../valiant-s-vp-versus-vnp-conjecture.md)

## Proof depends on

- [Valiant's VP versus VNP conjecture](../valiant-s-vp-versus-vnp-conjecture.md)

## Sources

- R. Raz, "Multi-linear formulas for permanent and determinant are of super-polynomial size", Journal of the ACM 56(2) (2009), Article 8, [doi:10.1145/1502793.1502797](https://doi.org/10.1145/1502793.1502797) (main theorem, stated in the abstract and Section 1).
