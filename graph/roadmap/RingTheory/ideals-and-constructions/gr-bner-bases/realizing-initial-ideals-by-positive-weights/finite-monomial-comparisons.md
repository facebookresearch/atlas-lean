# A positive integral weight for finitely many monomial comparisons

Fix a field $K$ and a monomial order $\tau$ on $K[x_1,\ldots,x_n]$. Suppose a finite list of pairs of exponent vectors $\alpha_j,\beta_j\in\mathbb N^n$ satisfies $x^{\alpha_j}>_\tau x^{\beta_j}$ for every pair in the list.

There are integers $a_1,\ldots,a_n>0$ such that

$$\sum_{i=1}^n a_i\alpha_{j,i}>\sum_{i=1}^n a_i\beta_{j,i}\qquad\text{for every }j.$$

The same weights work for all the listed comparisons; agreement on monomials outside the list is not required.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Monomial order](../monomial-order.md)

## Proof depends on

- [Monomial order](../monomial-order.md), for compatibility of strict comparison with multiplication.
- [Farkas certificates for linear rational arithmetic](../../../../TheoryOfComputation/decision-procedures/satisfiability-modulo-theories/farkas-certificates-for-linear-rational.md), for the rational inequality alternative, with denominators cleared to obtain integer coefficients.

Bruns–Conca apply the alternative to the differences $\alpha_j-\beta_j$. A nontrivial nonnegative integral combination with all coordinates nonpositive would contradict the prescribed strict comparisons after multiplying the corresponding monomials.
- [An exponent sum obstruction for strict monomial comparisons](strict-comparison-exponent-obstruction.md), to rule out a coordinatewise nonpositive sum with nonnegative integer multipliers that are not all zero.

## Expansion


The exponent sum obstruction rules out the integral certificate in the proof of Bruns–Conca, Proposition 3.15(a). The remaining step is to specialize the rational inequality alternative to the comparison inequalities together with $a_i>0$, account for the requirement that the comparison multipliers are not all zero, and clear denominators in the certificate and weight branches.

## Related results

- [Initial ideal for a monomial order](../../initial-ideals-of-determinantal-ideals/initial-ideal.md)
- [Gröbner basis](../is-groebner-basis.md)

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §3, monomial orders and weights, pp. 15–17, and Proposition 3.15(a), pp. 25–26. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
