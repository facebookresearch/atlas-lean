# Uniqueness with the universal roots fixed in order

Let $A$ be a commutative ring with identity and $f\in A[T]$ a monic polynomial of degree $n\geq1$. Write $S$ for its splitting algebra and $\tau_1,\ldots,\tau_n$ for the ordered universal roots. Suppose $S'$ is a commutative $A$-algebra with an ordered complete factorization of the image of $f$, with roots $\tau'_1,\ldots,\tau'_n$, satisfying the same universal mapping property for ordered complete factorizations. Then there is a unique $A$-algebra isomorphism $S\to S'$ carrying $\tau_i$ to $\tau'_i$ for every $i$. The ordering is part of the data that this isomorphism must preserve.

## Depends on

- [Maps out of the splitting algebra classify complete ordered factorizations](ordered-factorizations.md)
- [The universal roots give a complete factorization](universal-factorization.md)

## Proof depends on

- [Maps out of the splitting algebra classify complete ordered factorizations](ordered-factorizations.md)

## Expansion

Apply the universal mapping property in both directions and use uniqueness on the ordered generators to identify the two composites.

## Related results

- [Splitting fields are unique up to base-field isomorphism](https://github.com/facebookresearch/atlas-lean/blob/d56afed6ea4616d3caed3a19d61a23af82b51d0c/graph/roadmap/FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/uniqueness-of-splitting-fields.md)

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), J. Algebra Appl. 4 (2005), 59–75; arXiv:math/0211125v1, §1.5, p. 4, for the isomorphism between two universal algebras with labeled roots.
