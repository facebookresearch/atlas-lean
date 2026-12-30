# The first unit colon for a reduction with one extra generator

Let $R$ be a commutative ring with identity, $J$ an ideal, $y\in R$ and $I=J+(y)$ with $y\notin J$. Put

$$
C_n=(JI^{n-1}:y^n)=\{c\in R:cy^n\in JI^{n-1}\}\qquad(n\ge1).
$$

These ideals form an increasing sequence, and $C_n=R$ if and only if $I^n=JI^{n-1}$. Thus if $J$ is a reduction of $I$ with reduction number $r=\min\{j\ge0:I^{j+1}=JI^j\}$, then $r\ge1$ and $C_{r+1}/C_r$ is nonzero and cyclic with generator the residue class of $1$. For $n>r+1$ one has $C_n/C_{n-1}=0$.

## Depends on

- [Colon of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/colon-ideal.md)
- [Reduction of an ideal](../reduction.md)

## Proof depends on

- None beyond the statement prerequisites; expand the power of the sum of the two ideals.

## Expansion

Check the source for the indexing of the colon ideals. Distinguish the first unit ideal from earlier possible equalities between consecutive proper ideals.

## Sources

- Ferran Muiños and Francesc Planas-Vilanova, *The equations of Rees algebras of equimultiple ideals of deviation one*, DOI 10.1090/S0002-9939-2012-11398-X.
