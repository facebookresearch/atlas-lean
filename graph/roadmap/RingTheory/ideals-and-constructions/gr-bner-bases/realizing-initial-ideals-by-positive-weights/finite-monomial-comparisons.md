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

## Expansion

Formalize the strict positive-weight inequalities for the finite comparison list in Bruns–Conca, Proposition 3.15(a) (pp. 25–26).

## Related results

- [Initial ideal for a monomial order](../../initial-ideals-of-determinantal-ideals/initial-ideal.md)
- [Gröbner basis](../is-groebner-basis.md)

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §3, monomial orders and weights, pp. 15–17, and Proposition 3.15(a), pp. 25–26. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
