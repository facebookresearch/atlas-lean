# Homogeneity of a depth-four circuit

Let the coefficients of a depth-four circuit lie in a commutative semiring.
The circuit is *homogeneous at degree* $d$ if, for each summand $i$, there are
natural numbers $d_{ij}$ such that each [factor polynomial](polynomial-of-a-circuit-factor.md)
$Q_{ij}$ is homogeneous of degree $d_{ij}$ and

$$
\sum_{j=1}^{a_i}d_{ij}=d.
$$

Here homogeneity of a polynomial means all its nonzero terms have the given
degree. In particular a zero factor may be assigned any degree. The test is on
the resulting factor polynomials, not on each written monomial before
cancellation, and it is independent of the product fan-in bounds.

## Related topics

- [Depth-four circuit presentation](homogeneous-depth-four.md)
- [Polynomial of a depth-four circuit](polynomial-of-a-depth-four-circuit.md)
- [Is Homogeneous polynomial](is-homogeneous-polynomial.md)

## Sources

- [A. Gupta, P. Kamath, N. Kayal and R. Saptharishi, *Approaching the chasm at depth four*, ECCC TR12-098, revision 2](https://eccc.weizmann.ac.il/report/2012/098/revision/2/download/): §1, “The model”, equation (1) and the same-degree condition on its summands (p. 2). The assignment to a zero factor is the Lean convention.
