# Local maps between monoids

Let $M$ and $N$ be monoids and let $f:M\to N$ be a function. The map $f$ is **local** if, for every $x\in M$, the existence of a two-sided multiplicative inverse for $f(x)$ in $N$ implies the existence of one for $x$ in $M$. No preservation of multiplication or identity is assumed.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.18.1, Tag 07BI](https://stacks.math.columbia.edu/tag/07BI) and [Lemma 10.18.4, Tag 07BJ](https://stacks.math.columbia.edu/tag/07BJ), conditions (1) and (4), for unital ring homomorphisms between commutative local rings. These sources do not define locality for arbitrary functions between monoids.
- Mathlib: [IsLocalHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Units/Hom.lean#L270 "IsLocalHom").
