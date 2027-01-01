# Projective dimension of the quotient by the edge ideal of a cycle

Let $K$ be a field, $n\ge3$ and $R=K[x_1,\ldots,x_n]$, and let $I=(x_1x_2,x_2x_3,\ldots,x_{n-1}x_n,x_nx_1)$ be the edge ideal of the cycle with $n$ vertices. Write $n=3m$, $n=3m+1$ or $n=3m+2$. Then

$$
\operatorname{pd}_R(R/I)=2m,\quad2m+1,\quad2m+1
$$

in the three cases.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Projective dimension of an object](../../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md)

## Proof depends on

- [Lower bounds from the covering sets of squarefree monomial generators](covering-sets-of-monomial-generators.md)
- [Reduced homology of the independence complexes of paths and cycles](homology-of-independence-complexes-of-paths-and-cycles.md)
- In a short exact sequence $0\to X_1\to X_2\to X_3\to0$ of modules, $\operatorname{pd}X_2\le\max(\operatorname{pd}X_1,\operatorname{pd}X_3)$ and $\operatorname{pd}X_3\le\max(\operatorname{pd}X_1+1,\operatorname{pd}X_2)$ (`CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_X₂` and `CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃` in Mathlib)
- If the variable $x$ does not occur in the generators of an ideal $J$ of $R$, then multiplication by $x$ is injective on $R/J$. This follows by comparing the coefficients of the powers of $x$.

## Expansion

A good expansion has a page for the upper bound: for a path with $3k$, $3k+1$ or $3k+2$ vertices the projective dimension of the quotient by the edge ideal is at most $2k$, $2k$ or $2k+1$, and the cycle is reduced to paths by the exact sequence of a vertex variable $x$, with the ideals $I:x$ and $(I,x)$.

## Sources

- Margherita Barile, Dariush Kiani, Fatemeh Mohammadi and Siamak Yassemi, *Arithmetical rank of the cyclic and bicyclic graphs*, *Journal of Algebra and Its Applications* **11** (2012), no. 2, article 1250039, doi:[10.1142/S0219498811005634](https://doi.org/10.1142/S0219498811005634); in arXiv:0805.1657v2, Theorem B, p. 2, where the result is credited to Jacques.

The proof is derived here.
