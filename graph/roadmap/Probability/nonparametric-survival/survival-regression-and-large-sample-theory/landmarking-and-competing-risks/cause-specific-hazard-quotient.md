# Cause-specific hazard quotient

For a failure time `T`, a failure cause `J`, a cause `c`, a
time `t` and `h`, the conditional probability of `t < T ≤ t + h` and `J = c` given `T > t`, divided
by `h`: `P(t < T ≤ t + h, J = c | T > t) / h`, where the conditional probability is read as `0` when
`P(T > t) = 0`.

## Sources

- introduced here, for the quotient whose limit as `Δt ↓ 0` defines the cause-specific hazard `α_k(t)` of H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, which is stated there for the multistate process of two competing risks.
