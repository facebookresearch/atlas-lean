# Non-existence of complete discrete invariants for multiparameter persistence

For any number of parameters $n \ge 2$ over an infinite field $k$, there is no complete discrete invariant classifying finitely generated $n$-parameter persistence modules up to isomorphism, because the moduli space of isomorphism classes contains algebraic families of arbitrarily high dimension.

Let $n \ge 2$ be an integer and let $k$ be an infinite field (for example, an algebraically closed one). Identify $\mathbb{N}^n$-indexed persistence modules over $k$ with $\mathbb{N}^n$-graded modules over the polynomial ring $k[x_1, \dots, x_n]$ via the coordinate shift maps. In sharp contrast to the $n = 1$ classification over the PID $k[t]$ ([Crawley-Boevey's decomposition theorem](../persistence-modules-and-barcodes/exists-iso-sigma-interval-module.md) and [Zomorodian–Carlsson](../persistence-modules-and-barcodes/exists-iso-sigma-interval-module-nat-of.md)):

1. **Unbounded moduli dimension (Carlsson–Zomorodian 2009, Theorem 1).** Fixing the discrete multigraded Betti numbers (generator and relation degrees) of finitely presented $\mathbb{N}^n$-graded $k[x_1, \dots, x_n]$-modules, the space of isomorphism classes — the quotient of presentation matrices by grading-preserving basis changes — contains algebraic families whose dimension grows without bound as the number of generators and relations increases.
2. **Incompleteness of the rank invariant.** For $n \ge 2$, there exist finite-dimensional $\mathbb{N}^n$-persistence modules $M \not\cong N$ with identical [rank invariants](rank-invariant-fibered-barcode-and-matching-distance.md) $\rho_M = \rho_N$ (hence $d_{\mathrm{match}}(M, N) = 0$ while $d_I(M, N) > 0$).

Consequently, no discrete combinatorial summary analogous to a one-dimensional barcode can form a complete isomorphism invariant of multiparameter persistence modules.

## Depends on

- [Crawley-Boevey's decomposition theorem](../persistence-modules-and-barcodes/exists-iso-sigma-interval-module.md)
- [Barcodes of tame $\mathbb{N}$-persistence modules (Zomorodian–Carlsson)](../persistence-modules-and-barcodes/exists-iso-sigma-interval-module-nat-of.md)
- [Multiparameter persistence modules and interleaving distance](multiparameter-persistence-modules-and-interleaving.md)
- [Rank invariant, fibered barcode, and matching distance stability](rank-invariant-fibered-barcode-and-matching-distance.md)
- [Multigraded modules over a polynomial ring](../../../../RingTheory/syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/multigraded-polynomial-modules/multigraded-polynomial-module.md)
- [Degree-zero homomorphisms of multigraded modules](../../../../RingTheory/syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/multigraded-free-modules-and-graded-free-resolut/is-degree-zero.md)
- [Multigraded free module](../../../../RingTheory/syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/multigraded-free-modules-and-graded-free-resolut/multigraded-free-module.md)
- [Multigraded Betti number](../../../../RingTheory/syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/multigraded-betti-numbers-after-residue-field-ba/multigraded-betti-number.md)

## Proof depends on

- [Multiparameter persistence modules and interleaving distance](multiparameter-persistence-modules-and-interleaving.md)
- [Rank invariant, fibered barcode, and matching distance stability](rank-invariant-fibered-barcode-and-matching-distance.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)
- [Matrix representations of a finite quiver](../../../../AlgebraicGeometry/group-schemes/torsors-and-quotients/quiver-git/representation.md)
- [Change of bases in a quiver representation](../../../../AlgebraicGeometry/group-schemes/torsors-and-quotients/quiver-git/base-change.md)
- [Loop quiver representations with fixed bigraded Betti numbers](../../../../RingTheory/syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/loop-quivers-with-fixed-betti-numbers.md)

## Expansion

The remaining inputs are the equivalence between grid persistence modules and nonnegatively multigraded polynomial modules, the dimension bound for presentation orbits at fixed degrees, and separation by interleaving distance for nonisomorphic grid modules extended constantly on half-open unit cubes. The classification claim needs a precise definition of a discrete invariant.

## Sources

- G. Carlsson and A. Zomorodian, [The theory of multidimensional persistence](https://doi.org/10.1007/s00454-009-9176-0), *Discrete & Computational Geometry* 42 (2009), 71–93, §3, Theorem 1 and §4.
- M. Lesnick, [The theory of the interleaving distance on multidimensional persistence modules](https://doi.org/10.1007/s10208-015-9255-y), *Foundations of Computational Mathematics* 15 (2015), 613–650, §1.
