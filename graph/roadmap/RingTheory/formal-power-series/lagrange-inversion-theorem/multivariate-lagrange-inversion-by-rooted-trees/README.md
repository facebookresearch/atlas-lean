# Multivariate Lagrange inversion by rooted trees

For a system of coupled formal series, the classical determinant computes a coefficient after simultaneous substitution. Bender and Richmond give a second formula indexed by rooted trees: each variable chooses a factor to differentiate, and terms containing a directed cycle cancel. No convergence or limiting process is assumed.

## The system and its coefficients

- [The coupled series in multivariate inversion](coupled-series.md)
- [The determinant formula for coupled implicit series](determinantal-coefficient.md)

## From the determinant to trees

- [Differentiation assigned to the incoming edges](incoming-edge-derivatives.md)
- [The cycle signs in the expansion of a determinant](partial-permutations.md)
- [Cycle cancellation leaves only trees directed toward the root](cycle-cancellation.md)
- [The Bender–Richmond rooted-tree coefficient formula](rooted-tree-coefficient.md)

## Related results

- [Hermite's diagonal form of Lagrange inversion without side conditions](../coeff-mul-pow-eq-coeff-of-eq-x-mul-subst.md)
- [Hermite's diagonal form of Lagrange inversion](../hermite-lagrange-diagonal-formula.md)
- [Hermite's form of Lagrange inversion as a series identity](../hermite-lagrange-inversion.md)
- [Lagrange–Bürmann formula from the fixed-point equation alone](../fps-lagrange-burmann-coeff.md)
- [Lagrange–Bürmann formula, coefficient form](../fps-lagrange-burmann-coeff-2.md)
- [Formal differentiation in one chosen variable](https://github.com/facebookresearch/atlas-lean/blob/c0e08ebc9eaa96bfb19756a043b127e3903606ae/graph/roadmap/RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/first-partial-as-a-derivation.md), for partial differentiation of a multivariate formal series.
- [The coefficient shift for one formal partial derivative](https://github.com/facebookresearch/atlas-lean/blob/c0e08ebc9eaa96bfb19756a043b127e3903606ae/graph/roadmap/RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/coefficient-of-a-first-partial.md), for the coefficient formula used by a first partial.

## Sources

- E. A. Bender and L. B. Richmond, [*A Multivariate Lagrange Inversion Formula for Asymptotic Calculations*](https://mathweb.ucsd.edu/~ebender/reprints/99.pdf), *Electronic Journal of Combinatorics* 5 (1998), R33, §1, p. 2, for the classical determinant formula recalled in Theorem 1 and the tree formula of Theorem 2; §2, pp. 3–4, for the cycle expansion and cancellation.
