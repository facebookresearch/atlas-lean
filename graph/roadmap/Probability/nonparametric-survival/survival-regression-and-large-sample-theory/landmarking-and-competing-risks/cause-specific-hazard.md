# Cause-specific hazard of a failure time

For a failure time `T`, a failure cause `J` and a
cause `c`, the cause-specific hazard at time `t`,
`λ_c(t) = lim_{h → 0+} P(t < T ≤ t + h, J = c | T > t) / h`; when the limit does not exist, the
value is an unspecified real number.

## Sources

- introduced here, for the cause-specific hazard `α_k(t) = lim_{Δt ↓ 0} P(Z(t + Δt) = k | Z(t) = 0) / Δt` of H. Putter, M. Schumacher and H. C. van Houwelingen, "On the relation between the cause-specific hazard and the subdistribution rate for competing risks data: The Fine–Gray model revisited", Biom. J. 62(3) (2020), 790–807 (read at PubMed Central, PMC7216972), Sect. 2.1, which is stated there for the multistate process `Z` of two competing risks.
