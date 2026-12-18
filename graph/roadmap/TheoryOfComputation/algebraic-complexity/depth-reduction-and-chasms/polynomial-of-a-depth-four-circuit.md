# Polynomial of a depth-four circuit

For a depth-four circuit with coefficients in a commutative semiring, its
polynomial is the sum over the top summands of products of their
[factor polynomials](polynomial-of-a-circuit-factor.md):

$$
C=\sum_{i=1}^{s}\prod_{j=1}^{a_i}Q_{ij}.
$$

Each empty product contributes one, and the empty top sum is zero.

## Related topics

- [Depth-four circuit presentation](homogeneous-depth-four.md)
- [Polynomial of a circuit factor](polynomial-of-a-circuit-factor.md)
- [Evaluation of a depth-four circuit](evaluation-of-a-depth-four-circuit.md)
- [Eval polynomial](eval-polynomial.md)
- [Is Homogeneous polynomial](is-homogeneous-polynomial.md)

## Sources

- [A. Gupta, P. Kamath, N. Kayal and R. Saptharishi, *Approaching the chasm at depth four*, ECCC TR12-098, revision 3](https://eccc.weizmann.ac.il/report/2012/098/revision/3/download/): §1, “The model”, equation (1) and the definition of top fan-in (p. 2).
- [R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*, v9.0.3](https://github.com/dasarpmar/lowerbounds-survey/releases/tag/v9.0.3): Chapter 19, Definition 19.1 (layered expression, top fan-in and factor-degree bounds).
