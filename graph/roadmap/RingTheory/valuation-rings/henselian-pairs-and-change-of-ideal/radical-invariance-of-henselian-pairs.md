# The Henselian pair condition depends only on the radical of the ideal

Let $I$ and $J$ be ideals in a commutative ring $A$ with identity. If $\sqrt I=\sqrt J$, then $(A,I)$ is Henselian if and only if $(A,J)$ is Henselian. Equality of radicals means here that the same prime ideals of $A$ contain $I$ and $J$.

## Depends on

- [A ring Henselian at an ideal](henselian-at-an-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Radical of an ideal](../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md)
- [Two ideals have the same zero locus exactly when their radicals agree](../../commutative-rings/prime-spectrum-and-the-zariski-topology/same-zero-locus.md)
- [Reduction of idempotents over the same closed set](idempotent-tests-on-the-same-closed-set.md)

## Proof depends on

- [Two ideals have the same zero locus exactly when their radicals agree](../../commutative-rings/prime-spectrum-and-the-zariski-topology/same-zero-locus.md)
- [Testing a Henselian pair on idempotents in integral algebras](integral-algebra-idempotent-test.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extensions/integral-extension.md)
- [Extension and contraction of ideals along a ring homomorphism](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)

## Expansion

Use the common zero locus to compare reduction on idempotents for each integral algebra, including algebras not finite as modules. Apply the integral-algebra criterion in both directions. The comparison requires compatibility with reduction, not just matching the idempotents of the two quotients.

## Related results

- [The common zero locus after extension to an integral algebra](common-zero-locus-after-extension.md)

## Sources

- The Stacks Project Authors, [*The Stacks Project*](https://github.com/stacks/stacks-project/tree/58aa52616ac4dd2abbe09658e4f090f126371076), revision `58aa52616ac4dd2abbe09658e4f090f126371076` (9 December 2026), *More on Algebra*, [Lemma 15.11.7, Tag 09XJ](https://stacks.math.columbia.edu/tag/09XJ), [statement and proof](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L2737-L2750), with equality of zero loci as the hypothesis.
- The Stacks Project Authors, [*The Stacks Project*](https://github.com/stacks/stacks-project/tree/58aa52616ac4dd2abbe09658e4f090f126371076), revision `58aa52616ac4dd2abbe09658e4f090f126371076` (9 December 2026), *More on Algebra*, [Lemma 15.11.6, Tag 09XI](https://stacks.math.columbia.edu/tag/09XI), [conditions (1) and (4)](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/more-algebra.tex#L2553-L2567).
- The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PrimeSpectrum.zeroLocus_eq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L187), for the radical formulation.
