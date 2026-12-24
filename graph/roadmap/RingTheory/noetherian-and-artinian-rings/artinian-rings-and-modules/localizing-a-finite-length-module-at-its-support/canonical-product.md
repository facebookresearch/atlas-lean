# A finite-length module is the product of its localizations on its support

Suppose $R$ is a commutative ring with identity and $M$ is an $R$-module admitting a composition series. Let $S=\operatorname{Supp}_R(M)$, the set of primes $\mathfrak m$ for which $M_{\mathfrak m}\ne0$. The canonical $R$-linear map

$$M\longrightarrow \prod_{\mathfrak m\in S}M_{\mathfrak m},\qquad u\longmapsto (u/1)_{\mathfrak m\in S},$$

is an isomorphism. The product is taken once over each distinct prime in $S$, a finite set of maximal ideals. Scalars act on each factor through $R\to R_{\mathfrak m}$. When $M=0$ the support is empty and the product is the zero module.

## Depends on

- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [A module has finite length iff it is both Artinian and Noetherian](../finite-length-iff-artinian-noetherian.md), for the definition of finite length by a composition series.
- [Support of a module](../../../modules/module-support.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)

## Proof depends on


- [Local lengths count composition factors with a given annihilator](factor-multiplicities.md), for the finite support and the factors that survive at each of its points.
- [Id Of Bijective Smul](../../../../Algebra/not-yet-classified/localization-unit-iso/id-of-bijective-smul.md), for the localization that leaves a module unchanged when the denominators already act invertibly.
- [Membership is detected at the maximal ideals](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/mem-of-forall-mem-localized-at-maximal.md), for detecting a zero kernel and a full image by localizing at maximal ideals.
- [Localizing a finite-length factor at a different maximal ideal gives zero](distinct-maximal-localizations-vanish.md)

## Expansion

Two inputs remain: the canonical comparison from the localization of a finite product of modules to the product of their localizations, including the empty product, and the criterion that a linear map is an isomorphism if its localization at every maximal ideal is an isomorphism. The proof of Theorem (19.3) on p. 113 invokes (12.11) and (13.43), respectively, for these steps.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Theorem (19.3), pp. 112–113, for the canonical product isomorphism and its check after localization at maximal ideals.
