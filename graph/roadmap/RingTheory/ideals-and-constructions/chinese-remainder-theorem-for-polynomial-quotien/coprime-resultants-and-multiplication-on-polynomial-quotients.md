# Coprime resultants and multiplication on polynomial quotients

Let $R$ be an elementary divisor domain: a commutative integral domain over which every finite matrix admits Smith normal form. Take $f\in R[t]$ and monic polynomials $g_1,g_2\in R[t]$ of positive degrees. Set $g=g_1g_2$ and $n=\deg g$.

For a monic polynomial $h=t^d+h_{d-1}t^{d-1}+\cdots+h_0$ of positive degree, let $C_h$ have first row $(-h_{d-1},\ldots,-h_0)$, ones on the subdiagonal, and zeros elsewhere. In $R[t]/(h)$ set $v_h=([t^{d-j}])_{j=1}^{d}$, a column listing the power basis in descending order; then $C_h v_h=[t]v_h$. Thus $f(C_h)$ represents multiplication by $[f]$ with coefficient vectors written as rows in descending powers of $t$.

Use the resultant convention of Noferini and Williams: for $i=1,2$ put

$$
r_i=\operatorname{Res}(f,g_i)=\det f(C_{g_i})=\prod_{g_i(\theta)=0} f(\theta),
$$

where the product counts roots with multiplicity in a splitting field over $\operatorname{Frac}(R)$. If $(r_1,r_2)=R$, there exist $U,V\in\mathrm{GL}_n(R)$ such that

$$
U f(C_g) V = f(C_{g_1})\oplus f(C_{g_2}).
$$

The right side is a block diagonal matrix. This equivalence permits separate changes of basis in the domain and codomain of the multiplication map. It does not require $V=U^{-1}$. The coprimality hypothesis concerns the two resultants in $R$, not the ideals $(g_1)$ and $(g_2)$ of $R[t]$.

## Depends on


- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) gives $R[t]/(h)$; §3, equation (3.1) (v2, p. 6) specifies the companion convention for multiplication on it.
- [Mul Mod Linear Resultant](../../algebras-and-differentials/norms-traces-and-discriminants/det-mul-mod-linear-eq-resultant.md) identifies the determinant of multiplication modulo a monic polynomial with a resultant; that declaration places the monic modulus first, whereas (1.1) (v2, p. 2) writes $\operatorname{Res}(f,h)$.
- [Smith normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/smith-normal-form.md) describes the divisibility chain in the principal ideal domain case; here the elementary divisor domain hypothesis provides Smith forms, and a unimodular matrix means one whose determinant is a unit (v2, p. 4).
- [Companion matrix of a monic polynomial](monic-polynomial-companion-matrix.md)

## Proof depends on


- Lemma 5.1 (v2, pp. 9–10) puts $C_g$ by similarity into block lower triangular form with diagonal blocks $C_{g_2}$ and a reversed-basis version of $C_{g_1}^{\mathsf T}$.
- Lemma 5.4 (v2, p. 11) allows polynomial evaluation on that block triangular matrix by evaluating $f$ on each diagonal block while keeping the upper right block zero.
- In the proof of Theorem 6.3 (v2, p. 12), the authors use Smith forms and [Bézout’s identity for a greatest common divisor](../../factorization-domains/euclidean-domains/bezout.md) to remove the off-diagonal block when the two diagonal determinants are coprime; a matrix and its transpose have the same Smith form up to units.
- [Companion-matrix evaluation represents quotient multiplication](companion-matrix-quotient-multiplication.md)
- [Block triangular form of the companion matrix of a product](companion-matrix-product-block-form.md)
- [Polynomial evaluation on block lower triangular matrices](polynomial-block-triangular-evaluation.md)

## Expansion

Complete the two-sided equivalence for multiplication by $[f]$ on $R[t]/(g_1g_2)$. Use the descending-power row coordinates and identify each diagonal determinant as $\operatorname{Res}(f,g_i)=\det f(C_{g_i})$ for $i=1,2$, translating the existing determinant–resultant identity from its modulus-first convention. Establish that a lower off-diagonal block can be eliminated by invertible left and right multipliers over an elementary divisor domain when the two diagonal determinants generate the unit ideal. This includes the case where one determinant is zero and the other is a unit. Remove the reversal and transpose on the $g_1$ block by two-sided equivalence, using the fact that transposing a Smith reduction gives a Smith reduction of the transpose. Finally, interchange the diagonal blocks by a permutation of the basis and compose the equivalences to obtain $f(C_{g_1})\oplus f(C_{g_2})$ in the stated order.

## Sources

- Vanni Noferini and Gerald Williams, [*Matrices in companion rings, Smith forms, and the homology of 3-dimensional Brieskorn manifolds*](https://doi.org/10.1016/j.jalgebra.2021.07.018), *Journal of Algebra* **587** (2021), 1–19. Locators for [arXiv:1908.07331v2](https://arxiv.org/abs/1908.07331v2): equation (1.1), p. 2; equivalence and elementary divisor domains, p. 4; §3, (3.1) and Theorem 3.1, pp. 6–7; Lemmas 5.1 and 5.4, pp. 9–11; Theorem 6.3 and its proof, p. 12.
