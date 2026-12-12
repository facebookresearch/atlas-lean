# Equality of algebra maps at a common stage

Let $R$ be a commutative ring with identity. Let $F$ be a diagram of commutative rings indexed by a filtered category $J$, with compatible structure maps $R\to F_i$. Write $\lambda_i:F_i\to C$ for a colimit cocone in commutative rings. Assume the forgetful functor to sets preserves the colimit of this diagram: the underlying set of $C$, with the underlying maps $\lambda_i$, is a colimit in sets.

Let $S$ be an $R$-algebra essentially of finite type, that is, a localization of a finitely generated commutative $R$-algebra. Suppose $a:S\to F_i$ and $b:S\to F_j$ are $R$-algebra maps and $\lambda_i\circ a=\lambda_j\circ b$. Then there are an object $k$ and arrows $u:i\to k$ and $v:j\to k$ such that

$$F(u)\circ a=F(v)\circ b:S\longrightarrow F_k.$$

The same pair of arrows works on all elements of $S$; the stages need not be subrings of $C$.

## Related results

- [The ring of stage representatives in a filtered colimit](https://github.com/facebookresearch/atlas-lean/blob/df367f3bcfa625d8eb72448e1959f9d3403c83e8/graph/roadmap/Algebra/categories-of-algebraic-structures/rings-and-algebras/filtered-direct-limits-of-rings/ring-of-stage-representatives.md), for equality of individual representatives rather than of two homomorphisms.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (7.12)(1), p. 44, for a source algebra of finite type. The extension to essentially finite type is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/FinitePresentation.lean#L43 "RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit").
