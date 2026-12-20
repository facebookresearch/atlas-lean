# Products of fields are absolutely flat

Let $(K_i)_{i\in I}$ be a family of fields. With coordinatewise operations the ring $\prod_{i\in I}K_i$ is absolutely flat. The index set is not required to be finite.

## Depends on

- [Absolutely flat commutative ring](definition.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- [Ideal tests for absolute flatness](ideal-tests.md)
- [Absolute flatness via primes and local fields](prime-localizations.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)

## Expansion

The statement uses the [coordinatewise ring structure on an arbitrary product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Pi.lean#L95 "Pi.commRing"). The proof of Stacks 092G needs an idempotent tuple generating the same principal ideal as a given tuple, for an arbitrary index set. The coordinate restriction and finite product decompositions do not establish this step.

## Related reading

- [Products of rings and fields](../../ideals-and-constructions/products-of-rings-and-fields/README.md)

## Sources

- The Stacks Project, *More on Algebra*, [Tag 092G](https://stacks.math.columbia.edu/tag/092G), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, statement and proof, for an arbitrary family of fields.
