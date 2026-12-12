# Factoring an algebra map through one stage

Let $F$ be a filtered diagram of commutative rings with identity, with compatible ring maps $\alpha_i:R\to F_i$ from a fixed commutative ring. Let $\lambda_i:F_i\to C$ be a colimit cocone of this diagram in commutative rings. Assume that forgetting to sets preserves this colimit: the underlying set of $C$ with the maps $\lambda_i$ is also a colimit of the underlying sets.

Let $f:R\to S$ make $S$ a finitely presented $R$-algebra, and let $g:S\to C$ be a ring map satisfying $g\circ f=\lambda_i\circ\alpha_i$ for every $i$. There exist an index $i$ and a ring map $g_i:S\to F_i$ such that

$$g_i\circ f=\alpha_i,\qquad \lambda_i\circ g_i=g.$$

This gives a factorization as an $R$-algebra map. It does not specify a unique stage or a unique representative at that stage.

## Related results

- [The universal property of the filtered-colimit ring](https://github.com/facebookresearch/atlas-lean/blob/df367f3bcfa625d8eb72448e1959f9d3403c83e8/graph/roadmap/Algebra/categories-of-algebraic-structures/rings-and-algebras/filtered-direct-limits-of-rings/mapping-out-of-the-filtered-limit.md), which instead describes maps out of a filtered colimit.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (7.12)(2)(a)⇒(b), pp. 44–45, in the algebra case: the surjectivity direction gives a representative at one stage.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/FinitePresentation.lean#L78 "RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit").
