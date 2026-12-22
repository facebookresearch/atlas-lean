# Products of fields are absolutely flat

Let $(K_i)_{i\in I}$ be a family of fields. With coordinatewise operations the ring $\prod_{i\in I}K_i$ is absolutely flat. The index set is not required to be finite.

## Depends on

- [Absolutely flat commutative ring](definition.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- [Idempotents and clopen subsets of the prime spectrum](../../ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotents-and-clopen-subsets.md)
- [Ideal tests for absolute flatness](ideal-tests.md)
- [Absolute flatness via primes and local fields](prime-localizations.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)

## Expansion

- Define the ring $\prod_{i\in I}K_i$ by coordinatewise addition and multiplication, whose identity is the tuple with every coordinate equal to $1$ (The mathlib Community, 2026, [`Pi.commRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Pi.lean#L95 "Pi.commRing")).
- Prove that for $f=(f_i)\in\prod K_i$ the idempotent $e=(e_i)$, with $e_i=0$ if $f_i=0$ and $e_i=1$ otherwise, generates the same principal ideal as $f$ (stated without proof in The Stacks project authors, 2026, Tag 092G, proof).
- Prove that $D(f)$ is open and closed in $\operatorname{Spec}\prod K_i$ for every $f\in\prod K_i$ (The Stacks project authors, 2026, Tag 092G, proof).
- Prove that every prime ideal of $\prod K_i$ is maximal (The Stacks project authors, 2026, Tag 092G, proof, and Tag 04MG).
- Prove that $\prod K_i$ is reduced (used without proof in The Stacks project authors, 2026, Tag 092G, proof).

## Related reading

- [Products of rings and fields](../../ideals-and-constructions/products-of-rings-and-fields/README.md)

## Sources

- The Stacks Project, *More on Algebra*, [Tag 092G](https://stacks.math.columbia.edu/tag/092G), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, statement and proof, for an arbitrary family of fields.
