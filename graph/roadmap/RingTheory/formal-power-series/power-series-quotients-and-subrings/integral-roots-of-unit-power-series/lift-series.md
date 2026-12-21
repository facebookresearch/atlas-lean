# Lifting a formal power series along a surjective coefficient map

Let $R$ and $S$ be semirings with identity, not necessarily commutative, and let $\varphi:R\to S$ be a surjective unital semiring homomorphism. For every $h\in S[[x]]$ there exists $g\in R[[x]]$ such that

$$
\varphi([x^i]g)=[x^i]h\qquad\text{for every integer }i\ge 0.
$$

Here $x$ is central and $[x^i]$ denotes the coefficient of degree $i$.

## Related results

- [Changing the coefficients of a formal power series](coefficient-map.md)

## Sources

- Mathlib, [surjectivity of the induced map on power series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L490-L496).
