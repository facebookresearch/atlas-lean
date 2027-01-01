# Mixed products of admissible factors

Let $A$ be a group acting by automorphisms on a finite group $G$. Call an $A$-group $X$ *$A$-indecomposable* if $X\ne 1$ and it is not an internal direct product of two
nontrivial $A$-invariant subgroups.
Suppose $G$ has two internal direct decompositions

$$
G=G_1\times\cdots\times G_s=H_1\times\cdots\times H_t
$$

into admissible $A$-indecomposable subgroups, with the induced actions. An admissible isomorphism is a group
isomorphism commuting with the operators. The empty product is the trivial group.

For each integer $r$ with $0\le r\le s$, one can number the $H_j$ so that $s=t$, every $G_i$ is admissibly
isomorphic to $H_i$, and the following is an internal direct product:

$$
G=G_1\times\cdots\times G_r\times H_{r+1}\times\cdots\times H_t.
$$

At $r=0$ the first list is empty; at $r=s$ the second list is empty.

## Depends on

- [Group with operators](../group-with-operators.md)
- [Admissible subgroup of a group with operators](../admissible-subgroup.md)
- [Recognition of a group as the direct product of two normal subgroups](../../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md)
- [Recognition of a finite internal direct product](../../../group-basics/products-and-standard-examples/recognizing-a-finite-internal-direct-product.md)
- [Equivariant monoid homomorphism](../admissible-homomorphism.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Matching indecomposable factors with operators](matching-admissible-factors.md)
- [Exchange of an admissible direct factor](exchanging-an-admissible-factor.md)

## Expansion

For a prescribed $r$, the first target is an internal direct complement to $G_1\cdots G_r$ formed by $t-r$
of the $H_j$. The second is the existence of such a complement compatible with a full admissible matching:
its factors correspond exactly to $G_{r+1},\ldots,G_s$.

## Sources

- The argument is derived here. The inherited reference for the statement, not the intermediate steps, is J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01 (2025), Theorem 6.31, pp. 98–99, and Remark 6.33(b), p. 99 (not read; unverified).
