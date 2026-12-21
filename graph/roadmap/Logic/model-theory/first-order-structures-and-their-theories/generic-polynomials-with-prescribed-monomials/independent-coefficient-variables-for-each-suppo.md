# Independent coefficient variables for each support

For each index $i$, prescribe a finite set $S_i$ of monomials in variables indexed by $K$. The generic polynomial at $i$ is the sum over $m\in S_i$ of a coefficient variable indexed by $(i,m)$ times the product of the variables indexed by $j\in K$ to their exponents $m(j)$. Each exponent vector has finite support. The result lies in the free commutative ring with the coefficient indices and the original variable indices as disjoint sets of generators.

## Sources

- Mathlib, [`FirstOrder.Ring.genericPolyMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/FreeCommRing.lean#L41 "FirstOrder.Ring.genericPolyMap").
