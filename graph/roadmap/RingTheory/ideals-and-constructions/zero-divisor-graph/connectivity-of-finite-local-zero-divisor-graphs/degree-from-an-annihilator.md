# Counting the neighbors of a zero divisor by its annihilator

Let $R$ be a finite commutative ring with identity $1\ne0$, and $x$ a nonzero zero divisor. Put $\operatorname{ann}(x)=\{y\in R:yx=0\}$. Then

$$\deg_{\Gamma_R}(x)=\big|\operatorname{ann}(x)\setminus\{0,x\}\big|.$$

The set difference always removes zero. It also removes $x$ if $x^2=0$, since there is no loop at $x$.

## Depends on

- [Nonzero zero divisors](../vertex.md)
- [The zero-divisor graph](../zero-divisor-graph.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Degree of a vertex](../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)

## Proof depends on

- [Vertices are the nonzero zero divisors](../exists-vertex-iff.md)
- [Adjacency in the zero-divisor graph](../adj-iff.md)
- [Degree of a vertex](../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)

## Expansion

Identify the neighbors using the product and inequality conditions, then count them. A nonzero annihilator of the nonzero $x$ is itself a zero divisor.

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §2, p. 416, immediately after Definition 2.1.
