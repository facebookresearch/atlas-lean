# Polynomial of a circuit factor

For a depth-four circuit with coefficients in a commutative semiring, the
polynomial of factor $(i,j)$ is the sum of its listed monomials:

$$
Q_{ij}=\sum_{k=1}^{m_{ij}}c_{ijk}\prod_{v\in X}x_v^{e_{ijk}(v)}.
$$

Each monomial product is over the finite support of its exponent vector.
An empty list of monomials gives the zero polynomial.

## Related topics

- [Depth-four circuit presentation](homogeneous-depth-four.md)
- [Polynomial of a depth-four circuit](polynomial-of-a-depth-four-circuit.md)
- [Homogeneity of a depth-four circuit](homogeneity-of-depth-four-circuits.md)

## Sources

- [A. Gupta, P. Kamath, N. Kayal and R. Saptharishi, *Approaching the chasm at depth four*, ECCC TR12-098, revision 3](https://eccc.weizmann.ac.il/report/2012/098/revision/3/download/): §1, “The model”, equation (1) and the definition of top fan-in (p. 2).
