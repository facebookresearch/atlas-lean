# When a section of a derivation satisfies the weight-zero Rota–Baxter identity

Let $k$ be a commutative ring with identity and $F$ a commutative unital $k$-algebra. Let $D:F\to F$ be a $k$-linear derivation, so $D(xy)=D(x)y+xD(y)$. Let $P:F\to F$ be a $k$-linear section of $D$, meaning $D(P(x))=x$ for every $x\in F$.

Then $P$ satisfies the weight-zero Rota–Baxter identity

$$
P(x)P(y)=P(xP(y)+P(x)y)\qquad (x,y\in F)
$$

if and only if the image $P(F)$ is closed under multiplication. The image need not contain the identity of $F$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [A relative derivation with values in a semimodule](../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md)
- [Range of a linear map as a subspace of its target](../../../Algebra/modules/range-linear-map.md)

## Proof depends on

No additional prerequisites beyond the section condition, linearity and the derivation rule in the statement.

## Sources

- M. Rosenkranz, G. Regensburger, L. Tec and B. Buchberger, [*Symbolic Analysis for Boundary Problems: From Rewriting to Parametrized Gröbner Bases*](https://kar.kent.ac.uk/26236/1/sfbbook_final.pdf), in *Numerical and Symbolic Scientific Computing: Progress and Prospects*, Springer, 2012, pp. 273–331, [chapter DOI](https://doi.org/10.1007/978-3-7091-0794-2_13). In the linked copy, see the differential algebra and section axioms (2)–(3) on p. 11, Definition 8 and (8) on p. 14, and Proposition 9 and its proof on p. 15. The subalgebra condition there requires closure under products, not preservation of the unit.
