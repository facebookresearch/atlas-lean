# Formal smoothness of a finite product is equivalent to formal smoothness of its factors

Let $R$ be a commutative ring with identity, $I$ a finite set, and $A_i$ a commutative unital $R$-algebra for each $i\in I$. For the product algebra with its coordinatewise operations,

$$\prod_{i\in I}A_i\text{ is formally smooth over }R\quad\Longleftrightarrow\quad A_i\text{ is formally smooth over }R\text{ for every }i\in I.$$

Here formal smoothness of an algebra $C$ means that for each commutative $R$-algebra $B$ and each ideal $J$ of $B$ with $J^2=0$, every $R$-algebra map $C\to B/J$ lifts to $B$. No finite-presentation hypothesis on the factors is imposed. The finite set $I$ may be empty: the empty product is the zero ring, and the condition on its factors is vacuous.

## Related results

- [A factor of a formally smooth product is formally smooth](formal-smoothness-of-a-product-factor.md)
- [Formal smoothness is equivalent to the square-zero lifting test](https://github.com/facebookresearch/atlas-lean/blob/f5327202bf13aa406b108fd67545dd68e9e44090/graph/roadmap/RingTheory/algebras-and-differentials/smooth-and-formally-smooth-algebras/formal-smoothness-and-nilpotent-lifting/square-zero-lifting-test.md)
- [Lifting a finite orthogonal family whose sum is one](https://github.com/facebookresearch/atlas-lean/blob/bb48284e3e579a84f8b3a85415224d346ba99751/graph/roadmap/Algebra/rings-and-fields/idempotent-lifts-through-nil-ideals/lifting-a-complete-family.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.138.1 (Tag 00TI)](https://stacks.math.columbia.edu/tag/00TI), for the square-zero lifting definition of formal smoothness. The product assertion is the Mathlib theorem below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.FormallySmooth.pi_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Pi.lean#L47 "Algebra.FormallySmooth.pi_iff").
