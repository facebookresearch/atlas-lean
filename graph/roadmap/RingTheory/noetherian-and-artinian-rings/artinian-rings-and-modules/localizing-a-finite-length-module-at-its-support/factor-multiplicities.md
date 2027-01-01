# Local lengths count composition factors with a given annihilator

Let $R$ be a commutative ring with identity. Choose a composition series of an $R$-module $M$,

$$M=M_0\supsetneq M_1\supsetneq\cdots\supsetneq M_t=0,$$

and let $Q_i=M_{i-1}/M_i$ be its simple factors. Write $\mathfrak m_i=\operatorname{Ann}_R(Q_i)$ for the ideal of scalars that kill every element of $Q_i$. The support of $M$, the set of primes where its localization is nonzero, is the finite set $\{\mathfrak m_i:1\le i\le t\}$, and each of these ideals is maximal.

For every $\mathfrak m\in\operatorname{Supp}_R(M)$,

$$\ell_{R_{\mathfrak m}}(M_{\mathfrak m})=\bigl|\{i\in\{1,\ldots,t\}:\mathfrak m_i=\mathfrak m\}\bigr|.$$

A repeated annihilator gives one point of the support but counts once for each corresponding factor in the local length.

## Depends on

- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [A module has finite length iff it is both Artinian and Noetherian](../finite-length-iff-artinian-noetherian.md), for the definition of finite length by a composition series.
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md), for the annihilator ideal of each simple factor.
- [Support of a module](../../../modules/module-support.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Length of a module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)

## Proof depends on


- [Simple modules are the quotients by maximal left ideals](../../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/simple-modules-and-maximal-left-ideals.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md), for the residue field $R/\mathfrak m$ at a maximal ideal.
- [Support of the quotient M/IM of a finitely generated module](../../../modules/support-quotient-by-ideal-times-module.md), applied to the cyclic factor $R/\mathfrak m$ to test where its localization is zero.
- [Id Of Bijective Smul](../../../../Algebra/not-yet-classified/localization-unit-iso/id-of-bijective-smul.md), for the localization that leaves a module unchanged when the denominators already act invertibly.
- [Length of a module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md), for computing length from the surviving simple factors.
- [The annihilator of a maximal-ideal quotient is the maximal ideal](annihilator-of-maximal-ideal-quotient.md)
- [Localizing a module quotient gives the quotient of the localizations](localization-of-a-quotient.md)
- [Deleting repetitions from a localized composition series](localized-composition-series.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Theorem (19.3), pp. 112–113, for the support description and the count of factors at each support point; see the localized series (19.3.3), p. 113.
