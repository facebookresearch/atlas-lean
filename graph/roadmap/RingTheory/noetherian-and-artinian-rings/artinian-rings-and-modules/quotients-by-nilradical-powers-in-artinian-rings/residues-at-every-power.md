# The residue map for a quotient by a nilradical power

Let $R$ be a commutative Artinian ring with identity, $N$ its nilradical and $n\geq 0$ an integer. Taking a residue at each maximal ideal power gives an $R$-algebra isomorphism

$$R/N^n\;\xrightarrow{\ \sim\ }\prod_{\mathfrak m\in\operatorname{Max} R}R/\mathfrak m^n,
\qquad x+N^n\longmapsto (x+\mathfrak m^n)_{\mathfrak m}.$$

The product is finite. Thus every tuple of residues has a representative in $R$, unique **modulo $N^n$**. When $n=1$ the factors are the residue fields. When $n=0$ the left side and each factor are zero rings, since the zeroth power is $R$. If $R$ is the zero ring, the target is the empty product, also the zero ring.

## Related results

- [Nilradical powers are intersections of maximal-ideal powers](intersection-of-maximal-ideal-powers.md)
- [Structure theorem: an Artinian ring is a finite product of Artinian local rings](../artinian-product-of-local-rings.md)
- [Reading route: core graduate commutative algebra](../../../ideals-and-constructions/core-commutative-algebra-reading-route.md) — §4, “Noetherian and Artinian rings”, gives the reduced case and links its [residue-field decomposition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L620-L628).

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (1.14)(3)–(4), p. 5, with solution on p. 163: positive powers of comaximal ideals remain comaximal, and the finite Chinese remainder theorem identifies the quotient by their product with the product of the quotients. These are the Chinese remainder inputs only.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsArtinianRing.quotNilradicalPowEquivPi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L614 "IsArtinianRing.quotNilradicalPowEquivPi").
