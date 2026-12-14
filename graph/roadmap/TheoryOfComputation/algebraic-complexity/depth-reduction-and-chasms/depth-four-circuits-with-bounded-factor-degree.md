# Depth-four circuits with bounded factor degree

Let $X$ be a finite set of variables and $\mathbb F$ a field. Present a
depth-four circuit as a sum of $s$ products, whose factors $Q_{ij}$ are
polynomials obtained by collecting the listed monomials in each factor:

$$
C=\sum_{i=1}^{s}\prod_{j=1}^{a_i} Q_{ij}.
$$

The presentation belongs to the class $\Sigma\Pi^{[a]}\Sigma\Pi^{[t]}$ in the
*collected-factor degree* convention if $a_i\le a$ for every $i$ and every
monomial with nonzero coefficient in each $Q_{ij}$ has total degree at most
$t$. Thus the degree test is on the factor polynomial after collection, not
on individual entries of its monomial list. A zero factor meets every
nonnegative degree bound. The top fan-in is $s$. When no upper product
bound is specified, only the factor-degree bound is imposed.

When $t=1$, the factors are affine linear forms, giving the depth-three
$\Sigma\Pi\Sigma$ form. Homogeneity is a separate condition, not part of the
bounds on factor count and degree.

## Depends on

- [Depth-four circuit presentation](homogeneous-depth-four.md)
- [Polynomial of a circuit factor](polynomial-of-a-circuit-factor.md)
- [Polynomial of a depth-four circuit](polynomial-of-a-depth-four-circuit.md)

## Related topics

- [Product fan-in bounds for a depth-four circuit](depth-four-product-fan-in.md): the bound on the listed gates rather than on the collected factors.
- [Homogeneity of a depth-four circuit](homogeneity-of-depth-four-circuits.md)
- [Formal degree of a depth-three presentation](depth-three-formal-degree.md)

## Sources

- [A. Gupta, P. Kamath, N. Kayal and R. Saptharishi, *Approaching the chasm at depth four*, ECCC TR12-098, revision 3](https://eccc.weizmann.ac.il/report/2012/098/revision/3/download/): §1, “The model”, equation (1) and the paragraph immediately after it (p. 2), including the bounds on $d_i$ and each $Q_{ij}$ and the definition of top fan-in.
- [R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*, v9.0.3](https://github.com/dasarpmar/lowerbounds-survey/releases/tag/v9.0.3): Chapter 19, Definition 19.1 (depth-four polynomials, top fan-in and degree bounds on factors).
