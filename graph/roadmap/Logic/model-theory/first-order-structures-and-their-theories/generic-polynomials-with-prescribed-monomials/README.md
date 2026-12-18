# Generic polynomials with prescribed monomials

For each index $i$, prescribe a finite set $S_i$ of monomials in variables indexed by $K$. The generic polynomial at $i$ is the sum over $m\in S_i$ of a coefficient variable indexed by $(i,m)$ times the product of the variables indexed by $j\in K$ to their exponents $m(j)$. Each exponent vector has finite support. The result lies in the free commutative ring with the coefficient indices and the original variable indices as disjoint sets of generators.

## Idea

Different prescribed polynomials have independent coefficient variables even when a monomial occurs in both. Specialising those variables turns the formal sums into polynomials with chosen coefficients.

## Statements

- [Independent coefficient variables for each support](independent-coefficient-variables-for-each-suppo.md) (`FirstOrder.Ring.genericPolyMap`).
