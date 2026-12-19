# A surjective ring map is formally smooth exactly when its kernel is idempotent

Let $u:R\to A$ be a surjective unital map of commutative rings, and regard $A$ as an $R$-algebra by $u$. Write $J=\ker u$. Then $A$ is formally smooth over $R$ if and only if $J^2=J$, where the square is the product of ideals in $R$. This is an equality of ideals; the criterion does not assume that $J$ is finitely generated or require a choice of an idempotent generator.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Proposition 10.138.8(1)–(3), Tag 031J](https://stacks.math.columbia.edu/tag/031J), for the section test with the base ring itself as the presenting algebra.
- The Stacks Project, *Examples*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§110.42, Tag 060H](https://stacks.math.columbia.edu/tag/060H), for the square-zero lifting argument for a quotient by an idempotent ideal in a local example; the pinned criterion treats all surjective maps of commutative rings.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.FormallySmooth.iff_of_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Basic.lean#L432 "Algebra.FormallySmooth.iff_of_surjective").
