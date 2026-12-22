# Support is the union of the closed sets of the associated primes

Let $R$ be a commutative Noetherian ring with identity and $M$ any $R$-module. Its associated primes $\operatorname{Ass}_R(M)$ are the prime ideals equal to the annihilator $\{a\in R:am=0\}$ of some nonzero $m\in M$. For an ideal $J$, write $V(J)$ for the set of prime ideals containing $J$. Then

$$\operatorname{Supp}_R(M)=\bigcup_{\mathfrak q\in\operatorname{Ass}_R(M)}V(\mathfrak q).$$

In other words, $M_{\mathfrak p}\ne0$ exactly when $\mathfrak p$ contains an associated prime of $M$. In particular the support contains every associated prime. No finite generation of $M$ is required.

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Support of a module](../../../modules/module-support.md)
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), for the element-annihilator convention over a Noetherian ring.

## Proof depends on

- [Localizing a Noetherian commutative semiring preserves Noetherianity](../../noetherian-modules-and-rings-basics/localizations.md)
- [Associated primes after localization over a Noetherian ring](../associated-primes-localization-noetherian.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), applied to a nonzero localized module over the localized Noetherian ring.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Lemma (17.17) and its proof, p. 103; Definition (17.1), p. 101, for associated primes.
