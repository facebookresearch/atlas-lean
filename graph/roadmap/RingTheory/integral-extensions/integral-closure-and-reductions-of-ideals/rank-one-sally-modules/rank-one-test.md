# The numerical test for a Sally module of rank one

Let $(A,\mathfrak m)$ be a Cohen–Macaulay local ring of positive dimension $d$ with infinite residue field $k=A/\mathfrak m$. Let $I$ be an $\mathfrak m$-primary ideal and $Q=(a_1,\ldots,a_d)$ a minimal reduction of $I$. Write $T=A[Qt]\subseteq R=A[It]$ for the Rees algebras in an indeterminate $t$, and $S=IR/IT$ for the graded Sally module. Put $B=T/\mathfrak mT$, a standard graded polynomial ring in $d$ variables over $k$. Let $\ell$ denote module length over the indicated ring. Use the Hilbert coefficients $e_i=e_i(I)$ in the signed binomial expansion of the eventual polynomial for $n\mapsto\ell_A(A/I^{n+1})$. The equality $e_1=e_0-\ell_A(A/I)+1$ holds if and only if $\mathfrak mS=0$ and $S$ has rank one over $B$. The rank condition uses the induced action after annihilation: $S\otimes_B\operatorname{Frac}(B)$ has dimension one over $\operatorname{Frac}(B)$.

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

## Proof depends on

- [Testing locality on one plus a maximal ideal](../../../local-rings/local-rings-and-residue-fields/one-plus-maximal-ideal-criterion.md), for the unit test when showing that the maximal ideal annihilates a simple module over $T_{\mathfrak p}$, where $\mathfrak p=\mathfrak mT$.
- [The quotient by a prime embeds in its residue field](../../../local-rings/local-rings-and-residue-fields/residue-field-at-a-prime-ideal/quotient-embeds.md), for the injection of $B=T/\mathfrak p$ into $\kappa(\mathfrak p)$.
- [Factoring a ring map through the residue field at a prime](../../../local-rings/local-rings-and-residue-fields/residue-field-at-a-prime-ideal/factor-through-the-residue-field.md), for the map from $\kappa(\mathfrak p)$ to $\operatorname{Frac}(B)$.
- [Extending a domain embedding by taking quotients](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/extension-to-fractions.md), for the map in the other direction. The identification of these fields is needed before comparing length with rank.
- [The first Hilbert coefficient from a localized length](localized-length.md)
- [The only possible associated prime of the Sally module](associated-primes.md)
- [The zero divisors on a module over a Noetherian ring are the elements of its associated primes](../../../noetherian-and-artinian-rings/associated-primes-of-modules/zero-divisors-associated-primes.md)
- [Simple modules are exactly the modules of length one](../../../local-rings/length-of-modules/length-one-and-simplicity.md)
- [A surjective scalar map preserves module length](../../../local-rings/length-of-modules/length-under-surjective-scalars.md)
- [Length of a vector space over a division ring](../../../local-rings/length-of-modules/length-over-a-division-ring.md)

## Expansion

For $\mathfrak p=\mathfrak mT$, supply the annihilation of the simple localized module by $\mathfrak pT_{\mathfrak p}$ and the descent to annihilation before localization. Show that the two field maps above are inverse, and compare localization of a module killed by $\mathfrak p$ with tensoring over $B$ by its fraction field. Only then compare length and dimension.

## Sources

- Kazuho Ozeki, [*On the structure of Sally modules of rank one*](https://ring-theory-japan.com/ring/oldmeeting/2009/report2009/10Ozeki58-66.pdf), 2009 survey, setup on pp. 58 and 60; Proposition 3(3), p. 60, second assertion, and Theorem 1(1)–(2), p. 59.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*The structure of Sally modules of rank one*](https://arxiv.org/pdf/0710.1178v1), arXiv:0710.1178v1, Proposition 2.2(3), p. 5.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*Sally modules of rank one*](https://arxiv.org/pdf/0708.3426v1), arXiv:0708.3426v1, proof of Proposition 2.2(3), p. 8, the length-one argument.
