# Brun Titchmarsh Short Interval

The explicit pointwise Brun–Titchmarsh bound for primes in `(X - Y, X]`
in the reduced residue class `l` modulo `k`: for `Y ≤ X`, `k` coprime to `l`,
`10 ≤ z`, and `u = √(Y/k) > 1` (which forces `1 ≤ k`),
`(k.totient * log u / Y) * (primeCountingMod X k l - primeCountingMod (X - Y) k l)
≤ log u * (1 / log z + z ^ 2 / (4 * u ^ 2))`.
The sieve level `z ≥ 10` is free, and `u = √(Y/k) > 1`. This is the bound before
the final optimization in the paper.
