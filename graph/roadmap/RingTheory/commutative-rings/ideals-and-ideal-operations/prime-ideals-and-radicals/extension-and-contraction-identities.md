# Basic identities for the extension and contraction of ideals

Let $\varphi \colon R \to R'$ be a homomorphism of commutative rings with identity, let $\mathfrak a$ be an ideal of $R$ and $\mathfrak b$ an ideal of $R'$, and write $\mathfrak a^e$ for the extension of an ideal of $R$ and $\mathfrak b^c$ for the contraction of an ideal of $R'$, so that $\mathfrak a^{ec} = (\mathfrak a^e)^c$, and so on. Then:

1. $\mathfrak a \subseteq \mathfrak a^{ec}$ and $\mathfrak b^{ce} \subseteq \mathfrak b$;
2. $\mathfrak a^{ece} = \mathfrak a^e$ and $\mathfrak b^{cec} = \mathfrak b^c$;
3. if $\mathfrak b$ is an extension, that is, $\mathfrak b = \mathfrak a'^e$ for some ideal $\mathfrak a'$ of $R$, then $\mathfrak b^c$ is the largest ideal of $R$ whose extension is $\mathfrak b$: $(\mathfrak b^c)^e = \mathfrak b$, and every ideal $\mathfrak a''$ of $R$ with $\mathfrak a''^e = \mathfrak b$ satisfies $\mathfrak a'' \subseteq \mathfrak b^c$;
4. two ideals of $R'$ that are extensions of ideals of $R$ and have the same contraction are equal.

## Depends on

- [Extension and contraction of ideals along a ring homomorphism](extension-and-contraction-of-ideals.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideal.md)

## Proof depends on

- [Extension and contraction of ideals along a ring homomorphism](extension-and-contraction-of-ideals.md)
- [Ideal of a ring](../ideal.md)

## Expansion

The construction uses unital ring homomorphisms (Altman and Kleiman, (1.1)).

## Remarks

- Mathlib proves items 1 and 2 for homomorphisms of semirings: [Ideal.le_comap_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L199 "Ideal.le_comap_map"), [Ideal.map_comap_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L202 "Ideal.map_comap_le"), [Ideal.map_comap_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L228 "Ideal.map_comap_map") and [Ideal.comap_map_comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L232 "Ideal.comap_map_comap").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, Exercise (1.5), p. 3, with its solution on p. 162.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, 2.12, p. 7, for items 1 and 2.
