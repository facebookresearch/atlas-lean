# The preimage of a prime ideal under a ring homomorphism is prime

Let $\varphi \colon R \to R'$ be a homomorphism of commutative rings with identity, so that $\varphi(1) = 1$, and let $\mathfrak q$ be an ideal of $R'$. If $\mathfrak q$ is a prime ideal of $R'$, then its preimage $\varphi^{-1}(\mathfrak q) = \{x \in R : \varphi(x) \in \mathfrak q\}$ is a prime ideal of $R$. Conversely, if $\varphi$ is surjective and $\varphi^{-1}(\mathfrak q)$ is a prime ideal of $R$, then $\mathfrak q$ is a prime ideal of $R'$.

## Depends on

- [Prime ideal of a commutative ring](prime-ideal.md)
- [Ideal of a ring](../ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Extension and contraction of ideals along a ring homomorphism](extension-and-contraction-of-ideals.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Prime ideal of a commutative ring](prime-ideal.md)
- [The preimage of a multiplicative subset under a ring homomorphism is multiplicative](preimage-of-multiplicative-subset.md)


## Expansion

- Define a ring homomorphism $\varphi\colon R\to R'$ between commutative rings with identity as a map $\varphi$ with $\varphi(1)=1$ that is additive and multiplicative (Altman and Kleiman, 2013, (1.1), p. 1).

## Remarks

- Mathlib proves the first implication for homomorphisms of semirings: [Ideal.IsPrime.comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L137 "Ideal.IsPrime.comap").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, Proposition (2.8), p. 8.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, 2.12, p. 7, for the first implication.
