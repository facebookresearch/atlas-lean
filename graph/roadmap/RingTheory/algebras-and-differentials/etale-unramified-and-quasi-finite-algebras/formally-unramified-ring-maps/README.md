# Formally unramified ring maps

A unital homomorphism $f:R\to S$ of commutative rings is formally unramified if and only if $S$, with its $R$-algebra structure from $f$, has zero module of Kähler differentials over $R$. This is the $S$-module representing $R$-linear derivations out of $S$; its differential records infinitesimal variation relative to $R$.

## Idea

The condition rules out infinitesimal motion; it imposes no finite-generation requirement by itself.

## Statements

- [Formally unramified ring maps (`RingHom.FormallyUnramified`)](formally-unramified-ring-maps.md).
- [Testing formal unramifiedness on finite product factors (`Algebra.FormallyUnramified.pi_iff`)](testing-formal-unramifiedness-on-finite-product.md). This tests the defining condition when the target is a finite product.
- [A tensor witness for formal unramifiedness in essentially finite type (`Algebra.FormallyUnramified.iff_exists_tensorProduct`)](a-tensor-witness-for-formal-unramifiedness-in-es.md). In essentially finite type, this gives a concrete tensor criterion for the defining condition.
