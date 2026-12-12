# A factor of a formally smooth product is formally smooth

Let $R$ be a commutative ring with identity. Let $(A_i)_{i\in I}$ be any family of commutative unital $R$-algebras, and give $P=\prod_{i\in I}A_i$ its coordinatewise algebra structure. If $P$ is formally smooth over $R$, then $A_i$ is formally smooth over $R$ for every $i\in I$. The index set need not be finite.

In lifting terms, fix an index $i$, a commutative $R$-algebra $B$, and an ideal $J\subseteq B$ with $J^2=0$. Every $R$-algebra map $A_i\to B/J$ lifts to an $R$-algebra map $A_i\to B$. The assertion is that a lift exists, not that it is unique.

## Related results

- [Formal smoothness is equivalent to the square-zero lifting test](https://github.com/facebookresearch/atlas-lean/blob/f5327202bf13aa406b108fd67545dd68e9e44090/graph/roadmap/RingTheory/algebras-and-differentials/smooth-and-formally-smooth-algebras/formal-smoothness-and-nilpotent-lifting/square-zero-lifting-test.md)
- [Testing formal smoothness by a section modulo the square of a presentation kernel](https://github.com/facebookresearch/atlas-lean/blob/f5327202bf13aa406b108fd67545dd68e9e44090/graph/roadmap/RingTheory/algebras-and-differentials/smooth-and-formally-smooth-algebras/formal-smoothness-and-nilpotent-lifting/section-modulo-the-square-of-the-kernel.md)
- [Formal smoothness of a finite product is equivalent to formal smoothness of its factors](formal-smoothness-of-a-finite-product.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.138.1 (Tag 00TI)](https://stacks.math.columbia.edu/tag/00TI), for the square-zero lifting definition of formal smoothness. The product assertion is the Mathlib theorem below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.FormallySmooth.of_pi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Pi.lean#L26 "Algebra.FormallySmooth.of_pi").
