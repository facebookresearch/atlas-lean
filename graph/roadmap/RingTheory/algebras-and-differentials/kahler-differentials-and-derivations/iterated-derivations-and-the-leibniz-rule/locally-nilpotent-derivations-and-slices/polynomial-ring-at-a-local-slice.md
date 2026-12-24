# The polynomial-ring description after inverting a local-slice derivative

Let $B$ be a commutative integral domain containing $\mathbb Q$ and $D$ a nonzero locally nilpotent derivation on $B$. Put $A=\ker D$. If $r\in B$ satisfies $c=D(r)\ne0$ and $D(c)=0$, then

$$ B[1/c]=A[1/c][r],$$

where the right side is a polynomial algebra in the single element $r$ over $A[1/c]$. In this localization $r/c$ is a slice for the extended derivation. The polynomial-ring statement is made after inverting $c$, not necessarily over $A$ before localization.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Subring containing the identity](../../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [A relative derivation with values in a semimodule](../../differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md), over $\mathbb Z$.
- [Local nilpotence of a derivation](local-nilpotence.md)
- [Slices and local slices of a locally nilpotent derivation](slices.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Turning a local slice into a slice](rescaled-local-slice.md)

## Proof depends on

- [A relative derivation with values in a semimodule](../../differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md), over $\mathbb Z$ and $\mathbb Q$.
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [Induced map on localizations away from an element](../../../../ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/exists-ring-hom-away-comp-eq.md)
- [A slice gives a polynomial ring over the kernel](slice-theorem.md)
- [Invertible affine substitution in a polynomial ring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/invertible-affine-substitution.md), with coefficient $c$ and translation zero.

## Expansion

- Establish that $A$ contains $1$ and is a subring (Chitayat, MSc thesis, University of Ottawa, 2016, Lemma 2.1.9, p. 15). Check rational linearity of the ring derivations before and after localization (Corollary 2.2.4, p. 17).
- For a multiplicative subset $S$ of $A$ containing $1$, construct the derivation on fractions by $D_S(x/s)=D(x)/s$ (Chitayat, MSc thesis, University of Ottawa, 2016, Proposition 2.3.11, equation (5), p. 20). Check representative independence without cancelling a possible zero divisor.
- Establish the iterate formula with numerator $D^m(x)$ and unchanged denominator for every $m\ge0$ and deduce local nilpotence (Chitayat, Proposition 2.3.11, proof, p. 21).
- Identify the kernel with the image of $S^{-1}A$, accounting for the multiplier witnessing that a fraction vanishes and the case $0\in S$ (Chitayat, Proposition 2.3.11 and proof, pp. 20–21).

Specialize to the powers of $c$. Check that they avoid zero and that the localization is a domain containing the rationals. Identify the map on the localized constants with their inclusion. Apply the slice theorem over $\mathbb Q$ to the localized derivation and $r/c$. Transport the polynomial coordinate to $r$ by an invertible change of variable over the localized kernel. Do not assume finite generation of $B$.

## Sources

- Michael Chitayat, [*Locally Nilpotent Derivations and Their Quasi-Extensions*](https://ruor.uottawa.ca/server/api/core/bitstreams/3de10262-a7c6-4f3a-9d52-146e7de575a6/content), [University of Ottawa MSc thesis](https://ruor.uottawa.ca/items/cf723119-8941-4f7d-9b53-d059c22bfeb7), 2016, Corollary 1.3.3, p. 9, Lemma 2.1.9, p. 15, Corollary 2.2.4, p. 17, and Proposition 2.3.11, pp. 20–21, for the expansion steps on the localized domain, constant subring, rational linearity, local nilpotence and kernel.
- Harm Derksen, [*Locally Nilpotent Derivations*](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/09/LND1.pdf), lecture notes, PDF dated 24 July 2014, §4, Corollary 4.4 and the paragraph after it, p. 6, for the polynomial description in a slice, and the discussion after Definition 4.7, pp. 6–7, for the slice after localization.
- Daniel Daigle, [*Locally nilpotent derivations and the structure of rings*](https://arxiv.org/pdf/1806.10742v1), arXiv:1806.10742v1 (28 June 2018), §1.1(iii), p. 2, for the original polynomial-ring statement over a domain containing the rationals. [*Journal of Pure and Applied Algebra* **224** (2020), no. 4, 106201](https://doi.org/10.1016/j.jpaa.2019.106201) (not read; unverified).
- Nikhilesh Dasgupta and Sergey Gaifullin, [*On locally nilpotent derivations of polynomial algebra in three variables*](https://arxiv.org/pdf/2306.00510v1), arXiv:2306.00510v1 (1 June 2023), §1, p. 1, and §2, pp. 5–6, Proposition 2.6, for the affine case in characteristic zero. [*Matematicheskii Sbornik* **216** (2025), no. 4, 3–34](https://doi.org/10.4213/sm10094) (not read; unverified); [English translation, *Sbornik: Mathematics* **216** (2025), no. 4, 456–484](https://doi.org/10.4213/sm10094e) (not read; unverified).
