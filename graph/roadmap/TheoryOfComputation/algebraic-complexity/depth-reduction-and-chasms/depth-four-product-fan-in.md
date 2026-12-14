# Product fan-in bounds for a depth-four circuit

In a [depth-four circuit presentation](homogeneous-depth-four.md), the bounds
$(a,t)$ hold if every upper product has at most $a$ factors and every listed
bottom monomial has at most $t$ variable occurrences. In the notation of the
presentation, these conditions are

$$
a_i\le a\quad\text{for all }i,\qquad
\sum_{v\in X}e_{ijk}(v)\le t\quad\text{for all }(i,j,k),
$$

where each exponent sum is finite. These are the two product-layer bounds in
$\Sigma\Pi^{[a]}\Sigma\Pi^{[t]}$ notation. They apply to the listed gates,
including gates with coefficient zero and gates whose contributions cancel.

## Remarks

**The source's claims beyond the statement above.** The collected-polynomial
convention in Gupta, Kamath, Kayal and Saptharishi, ECCC TR12-098, revision 3
(§1, “The model”, equation (1), p. 2), reads: “where each $d_i\le a$ and each
$Q_{ij}$ is polynomial of degree bounded by $b$.”

## Related topics

- [Polynomial of a depth-four circuit](polynomial-of-a-depth-four-circuit.md)
- [Formal degree of a depth-three presentation](depth-three-formal-degree.md)
- [Homogeneity of a depth-four circuit](homogeneity-of-depth-four-circuits.md)

## Sources

- [A. Gupta, P. Kamath, N. Kayal and R. Saptharishi, *Approaching the chasm at depth four*, ECCC TR12-098, revision 3](https://eccc.weizmann.ac.il/report/2012/098/revision/3/download/): §1, “The model”, equation (1) and the definition of top fan-in (p. 2).
- [R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*, v9.0.3](https://github.com/dasarpmar/lowerbounds-survey/releases/tag/v9.0.3): Chapter 19, Definition 19.1 (layered expression, top fan-in and factor-degree bounds).
