# When the annihilator bound on vertex connectivity is strict

Let $R$ be a finite commutative local ring with maximal ideal $\mathfrak m$. Suppose the least positive $r$ with $\mathfrak m^r=0$ is at least four. If $\operatorname{ann}(x)\ne\operatorname{ann}(\mathfrak m)$ for every $x\in\mathfrak m$, then

$$\kappa_R>\alpha_R.$$

Failure of the witness condition is used together with the lower bound on the nilpotency index.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [The nilpotency index of the maximal ideal of a finite local ring](nilpotency-index-of-the-maximal-ideal.md)
- [The annihilator count for a finite local ring](nonzero-annihilator-count.md)
- [Cut sizes and minimum degree for a zero-divisor graph](cut-parameters.md)
- [Counting the neighbors of a zero divisor by its annihilator](degree-from-an-annihilator.md)

## Proof depends on

- [Common annihilators lie in every separating vertex cut](vertices-required-in-a-cut.md)
- [The common-annihilator lower bound on vertex connectivity](local-connectivity-bounds.md)
- [Adjacency in the zero-divisor graph](../adj-iff.md)
- [Vertex cuts separating two vertices](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stvertex-cut.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Paths to the square of the maximal ideal at nilpotency index four](paths-to-the-square-at-index-four.md)
- [Paths to a product at nilpotency index at least five](paths-to-a-product-at-index-at-least-five.md)

## Expansion


The paths after deleting $A_R$ use a surviving neighbor of each remaining vertex. For $r=4$ they lead to a surviving vertex in $\mathfrak m^2$; for $r\geq5$ they lead to a surviving product $uv$ with $u\in\mathfrak m^{r-3}$ and $v\in\mathfrak m$. To conclude strictness, apply the common-annihilator count and the forced-cut result: $A_R$ is the only possible separating cut of size at most $\alpha_R$, but deleting it leaves a connected graph containing an edge, so no deletion of at most $\alpha_R$ vertices can leave a single vertex either.

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §3, Proposition 3.6, p. 418, and its two cases on p. 419.
