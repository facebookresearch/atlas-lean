# The Hecke relations of a primitive form give multiplicativity and the local factors

Let
`R` be a commutative ring, `N` and `k` natural numbers, and `ε : ℕ → R` and `a : ℕ → R` with
`a 1 = 1`, such that for every `n`,
* `a (p n) = a p · a n - ε p · p^(k-1) · a (n / p)` for every prime `p ∤ N`, and
* `a (p n) = a p · a n` for every prime `p ∣ N`,

the term `a (n / p)` read as `0` when `p ∤ n`, and `k - 1` the subtraction of natural numbers, so
`0` when `k = 0`. Then `a (m n) = a m · a n` for coprime `m` and `n`, and, as formal power series
over `R`,
`∑_r a (p^r) X^r = 1 / (1 - a p X + ε p · p^(k-1) X^2)` for every prime `p ∤ N` and
`∑_r a (p^r) X^r = 1 / (1 - a p X)` for every prime `p ∣ N`, stated by multiplying out.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, formulas (1.6.1), (1.6.2) and (1.7.1)–(1.7.2), p. 509, for the relations and the Euler product of a primitive form.
