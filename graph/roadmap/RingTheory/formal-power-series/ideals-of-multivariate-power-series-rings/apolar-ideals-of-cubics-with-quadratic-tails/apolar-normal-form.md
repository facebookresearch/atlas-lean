# Apolar normal form for short Gorenstein local algebras with unbalanced Hilbert function

Let $K$ be an algebraically closed field of characteristic zero, and fix integers $m>n\ge 1$. Put $R=K[[x_1,\ldots,x_m]]$. Let $A=R/I$ be a local quotient of finite length with maximal ideal $\mathfrak m$ and residue field $K$. Its Hilbert function is $H_A(i)=\dim_K(\mathfrak m^i/\mathfrak m^{i+1})$ for $i\ge 0$, with $\mathfrak m^0=A$. In this Artinian local setting, Gorenstein means that $0:_A\mathfrak m$, the socle, has dimension one over $K$.

A series $g\in R$ acts on $F\in K[y_1,\ldots,y_m]$ by substituting the constant-coefficient operators $\partial/\partial y_i$ for $x_i$. Only terms of order at most $\deg F$ can contribute. Write $\operatorname{Ann}_R(F)=\{g\in R:g(\partial)F=0\}$ for the resulting ideal of $R$.

**Theorem (Elias–Rossi, Theorem 4.1).** The following are equivalent:

1. $A$ is Gorenstein and $H_A(0),H_A(1),H_A(2),H_A(3)$ are $1,m,n,1$, respectively, with $H_A(i)=0$ for $i>3$.
2. There exists a homogeneous cubic $F_3\in K[y_1,\ldots,y_n]$ such that its second partial derivatives span the space of linear forms in $y_1,\ldots,y_n$, and there is a $K$-algebra isomorphism

$$
A\ \cong\ R\big/\operatorname{Ann}_R\!\left(F_3+\sum_{j=n+1}^{m}y_j^2\right).
$$

The span condition is nondegeneracy in Remark 3.2; it is not a smoothness assumption. The presentation is up to isomorphism of algebras, not an assertion that $I$ in the original coordinates is this annihilator.

## Depends on

- Take an algebraically closed [Field](../../../../Algebra/rings-and-fields/field.md) of characteristic zero, in the sense of [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md). In $R$, [The variables span the kernel of the constant coefficient map](../span-range-x-eq-ker-constant-coeff.md); their images generate the maximal ideal of the quotient described in [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md).
- [Length of a module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md) is finite here. Use [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md), [Artinian ring](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md) and [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) for the local finite-length setting.
- [Gorenstein local ring](../../../local-rings/depth-and-regular-sequences/gorenstein-local-ring.md) is tested here by the socle, the ideal of elements annihilating $\mathfrak m$ as in [Colon of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/colon-ideal.md). For $H_A$ use the successive-layer dimensions, not their cumulative sum; compare the two functions in [Hilbert–Samuel function of a module over a Noetherian local ring](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-samuel-function.md).
- [Iterated partial derivatives of a homogeneous polynomial](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/partial-derivatives-of-homogeneous-polynomials/iterate-pderiv.md) gives the degree drop for the second derivatives of the cubic; here all mixed and repeated second partials are allowed.

## Proof depends on

- The cyclic inverse-system criterion gives $A\cong R/\operatorname{Ann}_R(G)$ for a degree-three generator $G$ (p. 6); the graded quotient $Q(0)$ identifies its nondegenerate cubic part in $n$ coordinates, and embedding dimension $m$ lets one discard the constant and linear parts (pp. 7–8, 15).
- [Diagonalization of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md) writes the pure quadratic part on the last $m-n$ coordinates as a weighted sum of squares; $H_A(1)=m$ forces every weight to be nonzero and algebraic closedness lets one rescale each to $1$, leaving only quadratic terms that involve a cubic coordinate (p. 15).
- Modulo $(x_1,\ldots,x_m)^4$, substitutions with identity linear part remove those remaining quadratics: the full ranks from the cubic's second derivatives and the calculation in the proof of Theorem 3.3 make the linear system for the substitutions solvable (pp. 16–18).

## Sources

- J. Elias and M. E. Rossi, *Isomorphism classes of short Gorenstein local rings via Macaulay’s inverse system*, *Trans. Amer. Math. Soc.* **364** (2012), no. 9, 4589–4604. DOI: `10.1090/S0002-9947-2012-05430-4`; Zbl 1281.13015. Locators for [arXiv:0911.3565v1](https://arxiv.org/abs/0911.3565v1): finite-length quotients, differential action and Hilbert function on p. 3; Remark 3.2 on pp. 8–9; Theorem 4.1 on p. 15, with its proof on pp. 15–18.
