# Maximal ideal criteria for a local homomorphism

Let $f:A\to B$ be a unital homomorphism between commutative local rings with maximal ideals $\mathfrak m_A$ and $\mathfrak m_B$. The following conditions are equivalent:

- $f$ is local.
- $f(\mathfrak m_A)\subseteq\mathfrak m_B$.
- $f^{-1}(\mathfrak m_B)=\mathfrak m_A$.
- An element of $A$ whose image is a unit in $B$ must be a unit in $A$.

## Remarks

Mathlib’s [equivalent criteria](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/RingHom/Basic.lean#L76 "IsLocalRing.local_hom_tfae") apply to commutative local semirings. Its locality predicate is [reflection of units](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Units/Hom.lean#L270 "IsLocalHom").

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.18.4, Tag 07BJ](https://stacks.math.columbia.edu/tag/07BJ), conditions (1)–(4).
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, §(10.18), p. 62, for the conditions on the maximal ideals.
