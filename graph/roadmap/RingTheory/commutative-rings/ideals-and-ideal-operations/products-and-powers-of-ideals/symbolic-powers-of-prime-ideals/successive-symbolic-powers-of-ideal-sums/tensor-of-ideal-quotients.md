# The tensor product of two homogeneous ideal quotients

Let $k$ be a field and let $A=k[x_1,\ldots,x_r]$ and $B=k[y_1,\ldots,y_s]$ be polynomial rings on disjoint variable sets, with $r,s\ge 1$. All variables have degree one. Put $R=A\otimes_k B=k[x_1,\ldots,x_r,y_1,\ldots,y_s]$. Let $I'\subseteq I\subseteq A$ and $J'\subseteq J\subseteq B$ be homogeneous ideals. For an ideal $L$ in either factor, write $LR$ for its extension along that factor's inclusion. Multiplication induces an isomorphism of graded $R$-modules

$$
(I/I')\otimes_k(J/J')\;\longrightarrow\;\frac{(IR)(JR)}{(I'R)(JR)+(IR)(J'R)}.
$$

It sends $(f+I')\otimes(g+J')$ to the class of $fg$. The quotients inherit the gradings of their polynomial rings. On the tensor product, a pure tensor of homogeneous elements has degree equal to the sum of their degrees, and $(a\otimes b)(u\otimes v)=au\otimes bv$ for $a\in A$, $b\in B$, $u\in I/I'$, and $v\in J/J'$.

## Depends on

- [Field](../../../../../../Algebra/rings-and-fields/field.md)
- [Homogeneous generators characterize homogeneous ideals](../../../../homogeneous-ideals-and-their-radicals/characterization-by-homogeneous-generators.md)
- [Extension and contraction of ideals along a ring homomorphism](../../../prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [Sum, intersection and product of two ideals](../../../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Quotient module](../../../../../../Algebra/modules/quotient-module.md)
- [The universal property of the tensor product of modules](../../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [The intersection of ideals extended from separate polynomial rings](extended-ideal-intersection.md)

## Sources

- Huy Tài Hà, Hop Dang Nguyen, Ngo Viet Trung and Tran Nam Trung, "Symbolic powers of sums of ideals", Mathematische Zeitschrift 294 (2020), 1499–1520, doi:10.1007/s00209-019-02323-8; arXiv:1702.01766v2, Section 3, Lemma 3.2, p. 7; for the graded setting, Section 4, p. 11.
