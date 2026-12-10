# Kronecker congruence for the modular polynomial

Let `p` be a prime and `Φ_p ∈ ℤ[X][Y]`,
monic in `Y` of degree `p + 1` with `Φ_p(j, j(q^p)) = 0` (the polynomial of
`ModularPolynomialData p`, unique for prime `p` by `ModularPolynomialData.eq_of_prime`). Then
`Φ_p(X, Y) ≡ (X^p - Y)(X - Y^p) = X^{p+1} + Y^{p+1} - X^pY^p - XY (mod p)`: the reduction of
`Φ_p` modulo `p` is `(X^p - Y)(X - Y^p)` in `𝔽_p[X][Y]`.

## Sources

- J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (22 March 2017), Theorem 6.1, p. 88 ("`F(X, Y) ≡ X^{p+1} + Y^{p+1} - X^pY^p - XY mod p`"), and the last paragraph of its proof, p. 90.
