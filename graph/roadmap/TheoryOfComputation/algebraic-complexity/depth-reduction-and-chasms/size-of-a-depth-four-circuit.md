# Size of a depth-four circuit

The size of a [depth-four circuit presentation](homogeneous-depth-four.md)
counts one output addition gate, a product gate for each top summand, an
addition gate for each factor, and a product gate for every listed monomial.
Variables and scalar coefficients do not count as extra gates. With $s$ top
summands, $a_i$ factors in summand $i$, and $m_{ij}$ listed monomials in factor
$(i,j)$, the size is

$$
1+\sum_{i=1}^{s}\left(1+\sum_{j=1}^{a_i}(1+m_{ij})\right).
$$

Each listed occurrence counts separately even when another gate has the same
monomial, or the coefficient is zero.

## Related topics

- [Depth-four circuit presentation](homogeneous-depth-four.md)
- [Product fan-in bounds for a depth-four circuit](depth-four-product-fan-in.md)
- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)

## Sources

- [A. Gupta, P. Kamath, N. Kayal and R. Saptharishi, *Approaching the chasm at depth four*, ECCC TR12-098, revision 3](https://eccc.weizmann.ac.il/report/2012/098/revision/3/download/): §1, “Background” (p. 1) and “The model” (p. 2). The displayed count is for the unshared layered presentation, counting operation gates but not inputs or scalar labels.
