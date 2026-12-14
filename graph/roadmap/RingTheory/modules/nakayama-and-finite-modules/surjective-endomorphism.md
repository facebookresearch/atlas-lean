# A surjective endomorphism of a finite module is invertible

Let $M$ be a finitely generated module over a commutative ring $A$ with identity.
If an $A$-linear map $u:M\to M$ is onto, then it is one-to-one as well and has an
$A$-linear inverse.

## Remarks

The general statement [OrzechProperty.bijective_of_surjective_endomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OrzechProperty.lean#L102 "OrzechProperty.bijective_of_surjective_endomorphism") is for a finitely generated left module (additively
a commutative monoid) over a semiring with identity having the Orzech property. This property
says that a surjection from a submodule of a finite module onto that module is injective.
Every commutative ring with identity has the property by
[CommRing.orzechProperty](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/FiniteType.lean#L627 "CommRing.orzechProperty"); Noetherianity is not assumed.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 2013 edition, Corollary 10.4, p. 61, for a finite module over a commutative ring; the Orzech-semiring generality belongs to the formal theorem.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, [Lemma 10.16.4 (Tag 05G8)](https://stacks.math.columbia.edu/tag/05G8).
