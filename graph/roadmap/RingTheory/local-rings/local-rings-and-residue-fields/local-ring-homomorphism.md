# Local homomorphism of local rings

Let $f:A\to B$ be a unital homomorphism between commutative local rings. It is called **local** if it reflects invertibility: for each $a\in A$, invertibility of $f(a)$ in $B$ implies invertibility of $a$ in $A$.

## Remarks

The formal [unit-reflection predicate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Units/Hom.lean#L270 "IsLocalHom") is defined for maps between monoids. The statement above uses the criterion only for homomorphisms of local rings.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.18.1, Tag 07BI](https://stacks.math.columbia.edu/tag/07BI) and [Lemma 10.18.4, Tag 07BJ](https://stacks.math.columbia.edu/tag/07BJ), especially conditions (1) and (4).
