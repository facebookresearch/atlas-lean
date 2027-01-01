# A slice gives a polynomial ring over the kernel

Let $B$ be a commutative integral domain over a field $k$ of characteristic zero. Let $D:B\to B$ be a locally nilpotent $k$-derivation. If $D(s)=1$ for some $s\in B$, evaluation at $s$ gives an isomorphism of $A$-algebras

$$A[T]\longrightarrow B,\qquad T\longmapsto s,\qquad A=\ker D.$$

Under this identification $D$ is ordinary formal differentiation with respect to $T$, with the coefficients in $A$ kept constant.

## Depends on

- [The additive order of one determines the characteristic](../../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md)
- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../../Algebra/rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Local nilpotence of a derivation](local-nilpotence.md)
- [Slices and local slices of a locally nilpotent derivation](slices.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Expansion in a slice with coefficients in the kernel](slice-expansion.md)
- [Slices and local slices of a locally nilpotent derivation](slices.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [A unit derivative forces uniqueness of polynomial expressions](unit-derivative-polynomial-uniqueness.md)

## Expansion


The expansion in powers of a slice is unique by the unit-derivative lemma, since the slice has derivative one. It remains to justify that evaluation at the slice carries formal differentiation to the given derivation.

## Related results

- [Comparing repeated ordinary differentiation with a Hasse derivative](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md)

## Sources

- Nikhilesh Dasgupta and Sergey Gaifullin, [*On locally nilpotent derivations of polynomial algebra in three variables*](https://arxiv.org/pdf/2306.00510v1), *Matematicheskii Sbornik* **216** (2025), no. 4, 3–34, DOI `10.4213/sm10094` (English translation, *Sbornik: Mathematics* **216**, 456–484). Locators in arXiv:2306.00510v1: §2, Theorem 2.5, p. 5.
- Daniel Daigle, [*Locally nilpotent derivations and the structure of rings*](https://arxiv.org/pdf/1806.10742v1), *Journal of Pure and Applied Algebra* **224** (2020), no. 4, 106201, DOI `10.1016/j.jpaa.2019.106201`. Locators in arXiv:1806.10742v1: §1.1(ii), p. 2, polynomial-ring conclusion for a domain containing the rationals.
- Harm Derksen, [*Locally Nilpotent Derivations*](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/09/LND1.pdf), author’s PDF of 24 July 2014, §4, Corollary 4.4 and the paragraph following it, p. 6.
