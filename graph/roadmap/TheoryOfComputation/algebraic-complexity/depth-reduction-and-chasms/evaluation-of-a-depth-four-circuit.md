# Evaluation of a depth-four circuit

Let a depth-four circuit have coefficients in a commutative semiring $R$,
and let $x:X\to R$ assign values to its variables. To evaluate a monomial gate
$(i,j,k)$, multiply its coefficient $c_{ijk}$ by the product of
$x(v)^{e_{ijk}(v)}$ over the finite support of its exponent vector. Add these
values within each factor, multiply the factor values within each summand,
and add the summand values to obtain the output in $R$.

## Related topics

- [Depth-four circuit presentation](homogeneous-depth-four.md)
- [Polynomial of a circuit factor](polynomial-of-a-circuit-factor.md)
- [Polynomial of a depth-four circuit](polynomial-of-a-depth-four-circuit.md)
- [Eval polynomial](eval-polynomial.md)

## Sources

- [A. Gupta, P. Kamath, N. Kayal and R. Saptharishi, *Approaching the chasm at depth four*, ECCC TR12-098, revision 3](https://eccc.weizmann.ac.il/report/2012/098/revision/3/download/): §1, “Background” and “The model”, equation (1) (pp. 1–2).
