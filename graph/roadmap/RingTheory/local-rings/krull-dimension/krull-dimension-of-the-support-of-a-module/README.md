# Krull dimension of the support of a module

The support records where a module survives localization. Its dimension records how long a chain of those primes can be. An empty support and a support consisting of one prime give different answers: the former has bottom dimension, whereas a single prime has dimension zero. The annihilator gives a way to calculate the dimension for finitely generated modules without assuming the base ring is Noetherian.

## Measuring the support

- [Dimension measured by prime chains in the support](prime-chains-in-the-support.md)
- [Bottom support dimension characterizes the zero module](empty-support-and-bottom-dimension.md)

## Comparison with ring dimension

- [Dimension of a finite module from its annihilator](quotient-by-the-annihilator.md)
- [The support dimension of a quotient ring as a module](dimension-of-a-cyclic-quotient.md)
- [Module support dimension is bounded by ring dimension](bound-by-the-ring-dimension.md)

## Maps and the local case

- [An injection cannot decrease support dimension](dimension-under-an-injection.md)
- [A surjection cannot increase support dimension](dimension-under-a-surjection.md)
- [Support of a zero-dimensional module over a local ring](dimension-zero-over-a-local-ring.md)

## Related results

- [Support of a module](../../../modules/module-support.md)
- [Krull dimension of a commutative semiring](../krull-dimension.md)
- [The depth of a nonzero finitely generated module over a Noetherian local ring is at most its dimension](../../depth-and-regular-sequences/depth-at-most-dimension.md)
- [The annihilator cuts out the support of a finite module](https://github.com/facebookresearch/atlas-lean/blob/a04b86069779655c9f3f2ac27f55c007ff525bde/graph/roadmap/RingTheory/local-rings/graduate-commutative-algebra/supports-and-annihilators/finite-module.md)
- [Support under an injective module map](https://github.com/facebookresearch/atlas-lean/blob/a04b86069779655c9f3f2ac27f55c007ff525bde/graph/roadmap/RingTheory/local-rings/graduate-commutative-algebra/supports-and-annihilators/injective-map.md)
- [Support under a surjective module map](https://github.com/facebookresearch/atlas-lean/blob/a04b86069779655c9f3f2ac27f55c007ff525bde/graph/roadmap/RingTheory/local-rings/graduate-commutative-algebra/supports-and-annihilators/surjective-map.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013: (13.26) and (13.27), p. 80, for support by localization and the annihilator formula for a finitely generated module; (13.35), p. 81, for empty support exactly when the module vanishes. Stability under specialization is posed as an exercise in (13.33), p. 81 (solution, p. 208). Section (21.1), p. 124, defines dimension by support chains for nonzero modules only.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [support dimension and its bottom value](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Module.lean#L29-L42); the value $-\infty$ for empty support is the Mathlib convention.
