# Associated primes of the module of linear maps

Let $M$ and $N$ be finitely generated modules over a commutative Noetherian ring $R$ with identity. Give $\operatorname{Hom}_R(M,N)$, the module of $R$-linear maps from $M$ to $N$, its pointwise operations. For any $R$-module $X$, let $\operatorname{Ass}_R(X)$ consist of the prime ideals of the form $\{r\in R:rz=0\}$ for some nonzero $z\in X$. The support $\operatorname{Supp}_R(X)$ consists of primes $\mathfrak p$ with $X_{\mathfrak p}\ne 0$, where $X_{\mathfrak p}$ is the localization of $X$ at $R\setminus\mathfrak p$.

Then

$$\operatorname{Ass}_R\bigl(\operatorname{Hom}_R(M,N)\bigr)=\operatorname{Supp}_R(M)\cap\operatorname{Ass}_R(N).$$

## Depends on

- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Support of a module](../../../modules/module-support.md)
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), for the description of associated primes by element annihilators over a Noetherian ring.

## Proof depends on

- [Testing an associated prime by embedding a cyclic quotient](../cyclic-submodule-test.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Localization preserves exactness at the middle term](localization-exact.md)
- [Localization preserves injective linear maps](localization-injective.md), applied to the embedding of $R/\mathfrak p$ into $\operatorname{Hom}_R(M,N)$.
- [Finite generation and finite presentation over a Noetherian ring](../../noetherian-modules-and-rings-basics/finite-presentations.md), applied to $M$.
- [Localizing Hom with a finitely presented source](localization-hom.md), for the comparison in (17.25.1).
- [Localizing a Noetherian commutative semiring preserves Noetherianity](../../noetherian-modules-and-rings-basics/localizations.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Associated primes after localization over a Noetherian ring](../associated-primes-localization-noetherian.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), applied to $R_{\mathfrak p}$.
- [The residue field at a prime as a field of fractions](residue-field-fractions.md), identifying the residue field with $(R/\mathfrak p)_{\mathfrak p}$.
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Nakayama's lemma for finitely generated submodules](../../../local-rings/nakayama-lemma.md), for the nonzero residue vector space of a nonzero finite module over $R_{\mathfrak p}$.
- [Every vector space has a basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [When the dual of a projective semimodule is nonzero](nonzero-dual.md), for the choice of a nonzero linear functional on $M_{\mathfrak p}/\mathfrak p M_{\mathfrak p}$ over the residue field.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Proposition (17.25) and its proof, p. 104; Definition (17.1), p. 101, for the element-annihilator convention; (12.2), p. 72, and Definition (13.26), p. 80, for localization at a prime and support.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for two inputs to the residue vector space argument: [Module.Finite.instLocalizationLocalizedModule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Finiteness.lean#L168-L176) for finite generation after localization and [Module.Projective.of_basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Projective.lean#L147-L154) for projectivity given a basis.
