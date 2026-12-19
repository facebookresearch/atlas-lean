# The Hilbert coefficient equality forces the third-power identity

Let $(A,\mathfrak m)$ be a Cohen–Macaulay local ring of positive dimension $d$ with infinite residue field $k=A/\mathfrak m$. Let $I$ be an $\mathfrak m$-primary ideal and $Q=(a_1,\ldots,a_d)$ a minimal reduction of $I$. Let $\ell$ denote module length over the indicated ring. Use the Hilbert coefficients $e_i=e_i(I)$ in the signed binomial expansion of the eventual polynomial for $n\mapsto\ell_A(A/I^{n+1})$. If $e_1=e_0-\ell_A(A/I)+1$, then $I^3=QI^2$.

## Depends on

- [Cohen–Macaulay local ring](../../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Primary ideals and their specified radicals](../../../noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md)
- [Reduction of an ideal](../reduction.md)
- [Hilbert coefficients in the signed binomial basis](signed-hilbert-coefficients.md)
- [Length of a module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)
- [Sum, intersection and product of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)

## Proof depends on

- The conditional bound $\operatorname{depth}\operatorname{gr}_I(A)\ge d-c$, where $c=\ell_A(I^2/QI)$, under both the numerical equality and $I^3=QI^2$. Apply it to the quotient by a superficial element only after proving the third-power equality there by induction (Goto, Nishida and Ozeki, arXiv:0710.1178v1, Proposition 2.5(2), p. 6, and its application on p. 8).
- [The numerical test for a Sally module of rank one](rank-one-test.md)
- [Realizing the Sally module as a proper homogeneous ideal](graded-ideal-realization.md)
- [Homogeneous components of the Sally module](homogeneous-pieces.md)
- [Generation in degree one and the third power of the ideal](generation-in-degree-one.md)
- [The adic associated graded ring is Noetherian](../../../local-rings/adic-and-derived-completion/adic-completion/artin-rees-and-krull-intersection/noetherian-associated-graded.md)
- [Depth of a module over a local ring](../../../local-rings/depth-and-regular-sequences/local-depth.md)
- [Ratliff–Rush closure of an ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/ratliff-rush-closure-and-ideal-powers/colon-union.md)
- [The largest ideal with the same sufficiently high powers](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/ratliff-rush-closure-and-ideal-powers/largest.md)

## Expansion

Separate dimension one from induction modulo a superficial element. Justify the descent of the coefficients and the lift when the associated graded ring has positive depth. In depth zero bound the dimension of the linear part of the ideal model, control the remaining generator and rule out a quadratic generator via the Ratliff–Rush closure. Include the final passage from a one-generator enlargement with stable square back to the cube of $I$.

## Sources

- Kazuho Ozeki, [*On the structure of Sally modules of rank one*](https://ring-theory-japan.com/ring/oldmeeting/2009/report2009/10Ozeki58-66.pdf), 2009 survey, setup on pp. 58 and 60; Theorem 7, p. 62, and its proof, pp. 63–64, including Remark 8.
- Shiro Goto, Koji Nishida and Kazuho Ozeki, [*The structure of Sally modules of rank one*](https://arxiv.org/pdf/0710.1178v1), arXiv:0710.1178v1, Theorem 3.1, pp. 7–10, Proposition 2.5(2), p. 6, used on p. 8, and Proposition 2.6, p. 6, used at the end of the proof.
