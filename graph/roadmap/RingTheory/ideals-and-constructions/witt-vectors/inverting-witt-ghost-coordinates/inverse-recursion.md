# Recovering a coordinate recursively from formal ghosts

Let $d$ be a natural number whose image in a commutative ring $R$ with identity is a unit. Use independent variables $Y_0,Y_1,\ldots$ for the prescribed ghost coordinates. The inverse coordinate polynomials $U_n\in R[Y_0,Y_1,\ldots]$ satisfy

$$U_n=\left(Y_n-\sum_{i=0}^{n-1}d^i U_i^{\,d^{n-i}}\right)(d^{-1})^n.$$

The sum runs only over earlier coordinates and is empty at $n=0$, when $U_0=Y_0$. All coefficients and the inverse of $d$ in this formula are taken in $R$. Primality of the natural parameter is not needed for this polynomial identity.

## Related results

- [The rational recursion isolates one output coordinate at a time](https://github.com/facebookresearch/atlas-lean/blob/9960761e31eea47050a024ad92afd9e8ec604c2d/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/universal-witt-coordinate-polynomials/triangular-rational-recursion.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [xInTermsOfW_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L195 "xInTermsOfW_eq").
