# Second isomorphism theorem for rings

Here rings are as in Judson: a [ring](../../../Algebra/rings-and-fields/ring.md) is an abelian group under addition with an associative multiplication that distributes over addition on both sides, neither commutativity nor an identity being required; a [subring](../../../Algebra/rings-and-fields/subring.md) of $R$ is a subset that is a ring under the operations of $R$, not required to contain an identity; an ideal of $R$ is a subring $J$ with $rJ \subseteq J$ and $Jr \subseteq J$ for every $r \in R$; and an isomorphism of rings is a bijective map preserving sums and products.

Let $R$ be a ring, let $I$ be a subring of $R$ and let $J$ be an ideal of $R$. Then $I \cap J$ is an ideal of $I$, and the quotient rings satisfy

$$
I/(I \cap J) \cong (I + J)/J ,
$$

where $I + J = \{a + b : a \in I,\ b \in J\}$ and $(I + J)/J$ is its quotient by $J$.

## Remarks

Judson proves the first isomorphism theorem for rings in the same section and leaves the proof of this one as Exercise 20 of Chapter 16, noting that it parallels the second isomorphism theorem for groups. Mathlib states a version for a ring homomorphism $f \colon S \to R$ and a ring congruence on $R$, as an isomorphism from the quotient of $S$ by the pulled-back congruence onto the image of $S$ in the quotient of $R$: [RingCon.comapQuotientEquivRange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Congruence/Hom.lean#L421 "RingCon.comapQuotientEquivRange").

## Depends on

- [Ring, not necessarily with an identity element](../../../Algebra/rings-and-fields/ring.md)
- [Subrings not required to contain 1](../../../Algebra/rings-and-fields/subring.md)

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, open textbook, the author's PreTeXt source at commit a2ee960cb1dd024b791bb745289beab69316e22f, https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/rings.xml, Chapter 16 (Rings), Section 16.3 (Ring Homomorphisms and Ideals), the theorem titled Second Isomorphism Theorem; rings, subrings and ideals are defined in Sections 16.1 and 16.3, and the proof is Exercise 20 of the chapter's exercises.
