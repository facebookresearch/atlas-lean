# Depth-four circuit presentation

A depth-four circuit presentation on a set of variables $X$, with coefficients
in a type $R$, is a layered sum of products of sums of monomials. It consists
of these data:

- A number $s$ of top summands, the top fan-in.
- For each summand $i$, a number $a_i$ of factors in its product.
- For each factor $(i,j)$, a number $m_{ij}$ of listed monomial gates in its sum.
- For each gate $(i,j,k)$, an exponent vector $e_{ijk}:X\to\mathbb N$ of finite
  support and a coefficient $c_{ijk}\in R$.

These counts describe the presentation, not the collected polynomial. Equal
exponents, including two identical monomial gates, may be listed separately.
No algebraic operations on $R$, homogeneity, or bounds on fan-in are part of
these data.

## Related topics

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)
- [Product fan-in bounds for a depth-four circuit](depth-four-product-fan-in.md)
- [Depth-four circuits with bounded factor degree](depth-four-circuits-with-bounded-factor-degree.md)
- [Homogeneity of a depth-four circuit](homogeneity-of-depth-four-circuits.md)
- [Size of a depth-four circuit](size-of-a-depth-four-circuit.md)
- [Formal degree of a depth-three presentation](depth-three-formal-degree.md)
- [Polynomial of a depth-four circuit](polynomial-of-a-depth-four-circuit.md)
- [Evaluation of a depth-four circuit](evaluation-of-a-depth-four-circuit.md)

## Sources

- [A. Gupta, P. Kamath, N. Kayal and R. Saptharishi, *Approaching the chasm at depth four*, ECCC TR12-098, revision 3](https://eccc.weizmann.ac.il/report/2012/098/revision/3/download/): §1, “The model”, equation (1) and the definition of top fan-in (p. 2).
- [R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*, v9.0.3](https://github.com/dasarpmar/lowerbounds-survey/releases/tag/v9.0.3): Chapter 19, Definition 19.1 (layered expression, top fan-in and factor-degree bounds).
