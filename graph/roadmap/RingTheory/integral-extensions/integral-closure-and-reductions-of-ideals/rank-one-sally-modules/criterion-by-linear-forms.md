# Rank-one Sally modules and ideals of independent linear forms

Let $(A,\mathfrak m)$ be a Cohen–Macaulay local ring. Its dimension $d$ is positive and its residue field $k=A/\mathfrak m$ is infinite. Let $I$ be $\mathfrak m$-primary and fix a minimal reduction $Q=(a_1,\ldots,a_d)$ of $I$: among the subideals $J\subseteq I$ for which $JI^u=I^{u+1}$ for some $u\ge0$, $Q$ is minimal under inclusion.

With $t$ an indeterminate, form $T=A[Qt]\subseteq R=A[It]\subseteq A[t]$, graded by the exponent of $t$. Write $B=T/\mathfrak m T$, a standard graded polynomial ring in $d$ variables over $k$. Following Vasconcelos' construction as recalled by Goto, Nishida and Ozeki, let $S=IR/IT$ be the Sally module of $I$ relative to $Q$, with its quotient grading as a $T$-module. Thus $S_0=0$ and $S_n$ identifies with $I^{n+1}/IQ^n$ for $n\ge1$.

Use $\ell_A$ for module length and define $e_i=e_i(I)$ by the eventual equality

$$
\ell_A(A/I^{n+1})=\sum_{i=0}^{d}(-1)^i e_i\binom{n+d-i}{d-i}\qquad(n\gg0).
$$

The following conditions are equivalent:

1. $e_1=e_0-\ell_A(A/I)+1$.
2. $\mathfrak m S=0$ and $S$ has rank one over $B$: with the induced $B$-action, $S\otimes_B\operatorname{Frac}(B)$ has dimension one over $\operatorname{Frac}(B)$.
3. For some integer $c$ with $1\le c\le d$, there exist $k$-linearly independent forms $X_1,\ldots,X_c\in B_1$ such that $S\cong (X_1,\ldots,X_c)B$ as graded $T$-modules. The ideal on the right has its grading from $B$ and its $T$-action through $T\to B$.

## Depends on

- [Cohen–Macaulay local ring](../../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Primary ideals and their specified radicals](../../../noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md)
- [Reduction of an ideal](../reduction.md)
- [The graded Sally module of an ideal relative to a reduction](sally-module.md)
- [Hilbert coefficients in the signed binomial basis](signed-hilbert-coefficients.md)
- [Length of a module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)
- [The special fiber of the reduction is a polynomial ring](polynomial-fiber-of-a-minimal-reduction.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Any two bases are indexed by sets of the same cardinality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)
- [Homogeneous components of the Sally module](homogeneous-pieces.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Hom Struct](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/hom-struct.md)
- [Testing membership in a homogeneous ideal by degree](../../../commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md)
- [Graded Algebra](../../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md)

## Proof depends on

- [The numerical test for a Sally module of rank one](rank-one-test.md) for conditions 1 and 2.
- [Realizing the Sally module as a proper homogeneous ideal](graded-ideal-realization.md) for a degree-preserving ideal model under condition 1.
- [The Hilbert coefficient equality forces the third-power identity](third-power.md)
- [Generation in degree one and the third power of the ideal](generation-in-degree-one.md)
- [Every vector space has a basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md) for the linear part of the ideal.

## Sources

- Kazuho Ozeki, [*On the structure of Sally modules of rank one*](https://ring-theory-japan.com/ring/oldmeeting/2009/report2009/10Ozeki58-66.pdf), 2009 survey, §1, p. 58, for the conventions; Theorem 1(1)–(3), p. 59, for the equivalence; §3, p. 62, for the use of degree-one generation.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*The structure of Sally modules of rank one*](https://arxiv.org/pdf/0710.1178v1), arXiv:0710.1178v1, §1, pp. 1–2, setup, coefficients and Vasconcelos' definition; Theorem 1.2(1)–(3), p. 3; Lemma 2.1 and Proposition 2.2, p. 5; Theorem 2.4, p. 6; §3, pp. 7–10, including Theorem 3.1.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*The structure of Sally modules of rank one*](https://doi.org/10.4310/MRL.2008.v15.n5.a5), *Mathematical Research Letters* **15** (2008), 881–892 (not read; unverified).
