# Associated primes of the module of linear maps

Let $M$ and $N$ be finitely generated modules over a commutative Noetherian ring $R$ with identity. Give $\operatorname{Hom}_R(M,N)$, the module of $R$-linear maps from $M$ to $N$, its pointwise operations. For any $R$-module $X$, let $\operatorname{Ass}_R(X)$ consist of the prime ideals of the form $\{r\in R:rz=0\}$ for some nonzero $z\in X$. The support $\operatorname{Supp}_R(X)$ consists of primes $\mathfrak p$ with $X_{\mathfrak p}\ne 0$.

Then

$$\operatorname{Ass}_R\bigl(\operatorname{Hom}_R(M,N)\bigr)=\operatorname{Supp}_R(M)\cap\operatorname{Ass}_R(N).$$

## Depends on

- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Support of a module](../../../modules/module-support.md)
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), for the description of associated primes by element annihilators over a Noetherian ring.

## Proof depends on

- [Associated primes after localization over a Noetherian ring](../associated-primes-localization-noetherian.md)
- [Testing an associated prime by embedding a cyclic quotient](../cyclic-submodule-test.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), applied to $R_{\mathfrak p}$.
- [Nakayama's lemma for finitely generated submodules](../../../local-rings/nakayama-lemma.md), for the nonzero residue vector space of a nonzero finite module over $R_{\mathfrak p}$.
- [Every vector space has a basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md), for choosing a nonzero linear functional on a nonzero residue vector space.

## Expansion

The remaining inputs are exactness of localization and localization of Hom for a finitely presented source (finite modules over a Noetherian ring are finitely presented). The proof identifies the residue field at $\mathfrak p$ with the localization of $R/\mathfrak p$ and uses a nonzero functional on the residue vector space.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Proposition (17.25) and its proof, p. 104; Definition (17.1), p. 101, for the element-annihilator convention.
