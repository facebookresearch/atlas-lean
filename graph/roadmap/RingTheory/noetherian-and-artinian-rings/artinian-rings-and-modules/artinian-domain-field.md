# An Artinian integral domain is a field

Let $R$ be a commutative ring with identity that is Artinian: every descending chain of ideals of $R$ is eventually constant. In Mathlib's formulation $R$ is Artinian as a module over itself, meaning that strict inclusion of ideals of $R$ is a well-founded relation, which is the same condition (see [Artinian ring](artinian-ring.md)). If $R$ is moreover an integral domain, so that $0 \ne 1$ in $R$ and a product of nonzero elements of $R$ is nonzero, then $R$ is a field: every nonzero element of $R$ has a multiplicative inverse in $R$. See [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md) and [Field](../../../Algebra/rings-and-fields/field.md).

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, Worldwide Center of Mathematics, open copy under the CC BY-NC-SA 3.0 license at <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (16.30), first assertion, p. 100, with its solution on pp. 219–220. Throughout the book every ring is commutative with identity, (1.1), p. 1.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [a commutative Artinian domain is a field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L525 "IsArtinianRing.isField_of_isDomain").
