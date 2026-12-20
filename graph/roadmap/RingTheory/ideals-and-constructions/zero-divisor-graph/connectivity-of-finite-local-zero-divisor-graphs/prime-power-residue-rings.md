# Vertex and edge connectivity for prime-power residue rings

For a prime $p$ and an integer $n\geq3$, take $R=\mathbb Z/p^n\mathbb Z$. The two cut parameters for its zero-divisor graph are

$$\kappa_R=\lambda_R=p-1.$$

The numerical statement concerns the graph on **nonzero** zero divisors and the specified range $n\geq3$.

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [The zero-divisor graph](../zero-divisor-graph.md)
- [Cut sizes and minimum degree for a zero-divisor graph](cut-parameters.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [Principal ideal ring and principal ideal domain](../../../factorization-domains/principal-ideal-ring.md)
- [One annihilator witness forces equality of the cut parameters](annihilator-witness.md)
- [The annihilator count for a finite local ring](common-annihilator.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Expansion

The maximal ideal in the residue ring is principal, so its generator supplies the annihilator witness. The remaining arithmetic is the count of the nonzero multiples of $p^{n-1}$ modulo $p^n$.

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §3, Corollary 3.3, p. 418, and the preceding observation for principal ideal rings.
