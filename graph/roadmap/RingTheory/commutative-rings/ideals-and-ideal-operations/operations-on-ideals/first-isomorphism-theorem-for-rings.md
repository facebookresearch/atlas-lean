# First isomorphism theorem for commutative rings

Throughout, as in Altman–Kleiman (1.1), rings are commutative with an identity element $1$, the zero ring (where $1 = 0$) is allowed, and ring maps preserve sums, products and $1$.

Let $\varphi \colon R \to R'$ be a ring map, with kernel $\operatorname{Ker}(\varphi) = \varphi^{-1}(0)$, an ideal of $R$, and image $\operatorname{Im}(\varphi) = \varphi(R)$, a subring of $R'$. Then the map

$$
R/\operatorname{Ker}(\varphi) \to \operatorname{Im}(\varphi), \qquad x + \operatorname{Ker}(\varphi) \mapsto \varphi(x),
$$

from the quotient ring is well defined and is an isomorphism of rings. It is the unique ring map $\psi \colon R/\operatorname{Ker}(\varphi) \to \operatorname{Im}(\varphi)$ whose composite with the quotient map $R \to R/\operatorname{Ker}(\varphi)$ is $\varphi$ with its target restricted to the image.

## Remarks

Judson states the theorem for rings that need not be commutative or have an identity, with ring homomorphisms only required to preserve sums and products: the kernel of a ring homomorphism $\psi \colon R \to S$ is an ideal, and there is a unique isomorphism $\eta \colon R/\ker\psi \to \psi(R)$ with $\psi = \eta\phi$, where $\phi$ is the canonical map to the quotient. Mathlib states it for an identity-preserving homomorphism between possibly noncommutative rings with identity, as [RingHom.quotientKerEquivRange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L115 "RingHom.quotientKerEquivRange").

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideal.md)
- [Quotient ring of a commutative ring by an ideal](../quotient-ring.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)

## Proof depends on

- [Quotient ring of a commutative ring by an ideal](../quotient-ring.md)
- [First isomorphism theorem for groups](../../../../GroupTheory/group-basics/first-isomorphism-groups.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of 1 September 2013 (13Ed1), author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf, Section 1, (1.6) (Residue rings), p. 3, display (1.6.1) and the paragraph before it, which proves that the map induced by $\varphi$ on $R/\operatorname{Ker}(\varphi)$ is unique and injective with image $\operatorname{Im}(\varphi)$; images of ring maps are subrings by (1.1), p. 1.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, open textbook, the author's PreTeXt source at commit a2ee960cb1dd024b791bb745289beab69316e22f, https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/rings.xml, Chapter 16 (Rings), Section 16.3 (Ring Homomorphisms and Ideals), the theorem titled First Isomorphism Theorem, with its proof; rings and their conventions are defined in Section 16.1.
