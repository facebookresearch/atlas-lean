# Graded tensor decomposition of successive binomial sums

Let $k$ be a field and let $A=k[x_1,\ldots,x_r]$ and $B=k[y_1,\ldots,y_s]$ be polynomial rings on disjoint variable sets, with $r,s\ge 1$ and all variables of degree one. Let $(I_i)_{i\ge 0}$ and $(J_j)_{j\ge 0}$ be homogeneous ideal filtrations as in the definition of the binomial sums $Q_n$ in $R=A\otimes_k B$. In particular, $I_0=A$ and $J_0=B$. For each nonnegative integer $n$, the inclusion $Q_{n+1}\subseteq Q_n$ holds by descent of the filtrations, and multiplication induces an isomorphism of graded $R$-modules

$$
\bigoplus_{i=0}^{n}(I_i/I_{i+1})\otimes_k(J_{n-i}/J_{n-i+1})\;\longrightarrow\; Q_n/Q_{n+1}.
$$

On summand $i$, the map sends $(f+I_{i+1})\otimes(g+J_{n-i+1})$ to $fg+Q_{n+1}$, using the inclusions into $R$. Each quotient has its inherited grading. On each tensor factor pair the degree of a homogeneous pure tensor is the sum of the degrees, and $a\otimes b$ acts by multiplication by $a$ on the first factor and by $b$ on the second. The direct sum has the componentwise grading and includes $i=0$ and $i=n$, with just one summand when $n=0$.

## Depends on

- [Binomial sums of two homogeneous ideal filtrations](binomial-sum-of-filtrations.md)
- [Field](../../../../../../Algebra/rings-and-fields/field.md)
- [Homogeneous generators characterize homogeneous ideals](../../../../homogeneous-ideals-and-their-radicals/characterization-by-homogeneous-generators.md)
- [Quotient module](../../../../../../Algebra/modules/quotient-module.md)
- [The universal property of the tensor product of modules](../../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [The intersection of ideals extended from separate polynomial rings](extended-ideal-intersection.md)
- [The tensor product of two homogeneous ideal quotients](tensor-of-ideal-quotients.md)

## Sources

- Huy Tài Hà, Hop Dang Nguyen, Ngo Viet Trung and Tran Nam Trung, "Symbolic powers of sums of ideals", Mathematische Zeitschrift 294 (2020), 1499–1520, doi:10.1007/s00209-019-02323-8; arXiv:1702.01766v2, Section 3, Proposition 3.3, pp. 7–8; graded application in Section 4, proof of Theorem 4.4, p. 13.
