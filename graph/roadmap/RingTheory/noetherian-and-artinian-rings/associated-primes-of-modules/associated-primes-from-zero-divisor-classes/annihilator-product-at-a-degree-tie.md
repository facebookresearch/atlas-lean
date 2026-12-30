# Strictly nested annihilators at a finite degree tie have zero product

Let $R$ be a commutative Noetherian ring with identity. In $\Gamma_E(R)$
a vertex $[u]$ is the class of a nonzero zero divisor under equality
of annihilators $\operatorname{ann}_R(u)=\{r\in R:ru=0\}$. Distinct
vertices are adjacent when their representatives multiply to zero.
Write $N([u])$ for the set of neighbors of $[u]$.

Suppose $[x]$ and $[y]$ have the same finite number of neighbors and

$$
A=\operatorname{ann}_R(x)\subsetneq B=\operatorname{ann}_R(y).
$$

Then

$$
N([x])\setminus\{[y]\}=N([y])\setminus\{[x]\}
\qquad\text{and}\qquad AB=(0).
$$

In particular, any two distinct vertices in the common set are adjacent.
The two equal degrees need not be maximum degrees, and only the two
neighborhoods are assumed finite.

## Depends on

- [The graph of zero divisors with equal annihilators identified](graph-of-annihilator-classes.md)
- [Degree of a vertex](../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)
- [Sum, intersection and product of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)

## Proof depends on

- [Equal annihilators preserve the zero-product test](zero-product-under-equal-annihilators.md)

## Expansion

Prove that each element of $B\setminus A$ belongs to one of the two
endpoint classes, then compare that element with its translates by $A$.

## Sources

The zero-product criterion at a tie is derived here from the graph and
ideal definitions.
