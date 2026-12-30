# Lower bounds from the covering sets of squarefree monomial generators

Let $K$ be a field, $R=K[x_1,\ldots,x_n]$, and let $u_1,\ldots,u_r$ be squarefree monomials in $R$ that generate the ideal $I$. Call a set $J\subseteq\{1,\ldots,r\}$ *covering* if every variable $x_1,\ldots,x_n$ divides at least one $u_l$ with $l\in J$. Let $A^p$ be the $K$-vector space with a basis of the covering sets $J$ with $|J|=p$, and let

$$
d:A^p\to A^{p+1},\qquad d(J)=\sum_{l\notin J}(-1)^{|\{j\in J:\,j<l\}|}\,J\cup\{l\} .
$$

Then $(A^\bullet,d)$ is a cochain complex. If $H^p(A^\bullet)\ne0$, then

1. every finite set of polynomials that generates an ideal with the radical $\sqrt I$ has at least $p$ elements, that is, the arithmetical rank of $I$ is at least $p$;
2. $\operatorname{pd}_R(R/I)\ge p$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Radical of an ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [Projective dimension of an object](../../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md)

## Proof depends on

- [Čech cohomology bounds the number of equations of an ideal up to radical](../../../local-rings/graduate-commutative-algebra/local-cohomology-and-duality/cech-cohomology-bounds-the-number-of-equations.md), for item 1
- [Tor by deriving the first tensor factor](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/category-theory-tor-prime.md), for item 2
- A left derived functor is computed by any projective resolution (`CategoryTheory.ProjectiveResolution.isoLeftDerivedObj` in Mathlib). So Taylor's free resolution of $R/I$ computes $\operatorname{Tor}_p(R/I,K)$, and $\operatorname{Tor}_p(R/I,K)=0$ for $p>\operatorname{pd}_R(R/I)$.

## Expansion

A good expansion has a page for Taylor's resolution of $R/I$. Then $A^\bullet$ is the part of multidegree $(-1,\ldots,-1)$ of the Čech complex of $u_1,\ldots,u_r$, and its dual is the part of multidegree $(1,\ldots,1)$ of Taylor's resolution modulo the variables.

## Sources

- Margherita Barile, Dariush Kiani, Fatemeh Mohammadi and Siamak Yassemi, *Arithmetical rank of the cyclic and bicyclic graphs*, *Journal of Algebra and Its Applications* **11** (2012), no. 2, article 1250039, doi:[10.1142/S0219498811005634](https://doi.org/10.1142/S0219498811005634); in arXiv:0805.1657v2, p. 3, for the general inequality $\operatorname{pd}_R(R/I)\le\operatorname{ara}(I)$ for squarefree monomial ideals, which is credited there to Lyubeznik.

The statement and its proof are derived here.
