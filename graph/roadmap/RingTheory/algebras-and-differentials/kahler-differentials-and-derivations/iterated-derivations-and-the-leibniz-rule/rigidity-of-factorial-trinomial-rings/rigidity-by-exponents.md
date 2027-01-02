# Arzhantsev's rigidity criterion for factorial trinomial rings

Work over a field $K$ of characteristic zero, assumed algebraically closed. For $i=0,1,2$, choose $n_i\ge 1$ indeterminates $T_{i1},\ldots,T_{in_i}$, with the three blocks disjoint. Choose positive integers $\ell_{ij}$ and put

$$
M_i=\prod_{j=1}^{n_i}T_{ij}^{\ell_{ij}},\qquad f=M_0+M_1+M_2,\qquad A=K[T_{ij}]/(f).
$$

Assume $\sum_j\ell_{ij}\ge 2$ for each $i$ (no linear term in $f$) and assume that $A$ is a unique factorization domain. A $K$-derivation of $A$ is a $K$-linear map $D:A\to A$ with $D(uv)=uD(v)+vD(u)$. It is *locally nilpotent* if for every $u\in A$ some positive iterate $D^m(u)$ is zero; $m$ may depend on $u$.

**Theorem (Arzhantsev, Theorem 1).** The ring $A$ is rigid, meaning that its only locally nilpotent $K$-derivation is the zero map, if and only if $\ell_{ij}\ge 2$ for every $i,j$. This tests the exponent of each variable, not just the total degree of its monomial.

## Depends on

- For the coefficient [Field](../../../../../Algebra/rings-and-fields/field.md), [Characteristic of a field](../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) is zero; algebraic closedness means that every nonconstant univariate polynomial has a root in $K$, as in [Every field has an algebraic closure](../../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md).
- The ambient polynomial ring is `MvPolynomial` over $K$, with one indeterminate for each block-index pair $(i,j)$; the [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) gives $A$ by imposing $f=0$.
- Factoriality is a condition on $A$ itself: it is an integral domain with factorization unique up to units and reordering, equivalently the prime-factor criterion in [Unique factorization tested by products of primes](../../../../factorization-domains/criteria-for-unique-factorization/prime-factor-test.md).
- Iteration is composition of the same derivation, as in [Leibniz rule for iterated derivations](../iterated-leibniz-rule/iterate-mul.md), rather than a sequence of separately chosen operators.

## Proof depends on

- If an exponent is one, Lemma 1 pairs its variable with one from another block to construct a nonzero triangular locally nilpotent derivation annihilating $f$, so it descends to the quotient (p. 3).
- The complexity-one torus action gives $A$ a lattice grading (see [Graded Algebra](../../../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md) for the quotient construction); by Liendo's reduction recalled on p. 6, finding any nonzero locally nilpotent derivation on $A$ guarantees the existence of one that is both nonzero and homogeneous for this grading.
- Lemma 2 rules out vertical type: a derivation of this type kills the invariant rational functions, including the ratios of the $M_i$, and local nilpotence then forces it to vanish on the generators (p. 4).
- Proposition 1 and Remark 1 describe three polyhedral coefficients on the projective line: when every exponent is at least two, none has a vertex in the grading's dual lattice, whereas the horizontal-type criterion recalled in §4 permits at most two exceptions to an integral choice, excluding the remaining type (pp. 6–7).
- [Lattice grading of a trinomial ring](lattice-grading-of-a-trinomial-ring.md)
- [A locally nilpotent derivation at an exponent of one](locally-nilpotent-derivation-at-exponent-one.md)
- [Vertical locally nilpotent derivations of trinomial rings vanish](vertical-locally-nilpotent-derivations-vanish.md)
- [Nonintegral vertices of the three trinomial coefficients](nonintegral-vertices-of-trinomial-coefficients.md)

## Expansion


Use the explicit exponent-one derivation for nonrigidity, then separate vertical vanishing from the nonintegral-vertex obstruction in the rigidity direction. Develop derivations and elementwise local nilpotence on the quotient, the reduction to a homogeneous derivation, and the horizontal-type criterion that permits at most two nonintegral vertex choices.

## Related results

- [Local nilpotence of a derivation](https://github.com/facebookresearch/atlas-lean/blob/b48341a96c02b99f18ea4db662d8a03510382586/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/local-nilpotence.md) gives the elementwise condition for a derivation; the criterion here determines whether a nonzero such derivation exists on this class of rings.

## Sources

- Ivan Arzhantsev, *On rigidity of factorial trinomial hypersurfaces*, *International Journal of Algebra and Computation* **26** (2016), no. 5, 1061–1070, DOI `10.1142/S0218196716500442`. Locators for [arXiv:1601.02251v3](https://arxiv.org/abs/1601.02251v3): setup and Theorem 1 pp. 1–2; Lemmas 1–2 pp. 3–4; Proposition 1, Remark 1 and the proof of Theorem 1 pp. 6–7.
