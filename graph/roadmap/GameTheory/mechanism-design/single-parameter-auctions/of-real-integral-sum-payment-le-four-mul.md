# OPT ≤ 4 AR for arbitrary regular laws

**OPT ≤ 4 AR for arbitrary regular laws**, against the extended anonymous-reserve
benchmark, from `OPT ≤ 4 AP` and `AP ≤ AR`. The class is that of
`SingleItemPricing.integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular`: the bound is
`ofReal (∫ ∑ x) ≤ 4 · SingleItemPricing.anonymousReserveBenchmark ν` in `ℝ≥0∞`. It holds for each
mechanism of the stated class. It bounds that mechanism’s expected payment, without selecting an
optimal mechanism.

The bidders are independent. Each marginal is a probability law on `[0, ∞)` whose revenue curve
is concave on `(0, 1]`. The class: measurable allocations in `[0, 1]` summing to at most one at each
profile; payments `x` jointly Bochner integrable, of either sign; interim incentive compatibility
for all types and reports in `[0, ∞)`; interim individual rationality at type `0`. The interim
rules are Bochner integrals of report slices, `0` by convention at a report whose payment slice is
not integrable; the `…_of_slices` version assumes every slice at every report `s ≥ 0` integrable.

## Sources

- J. D. Hartline and T. Roughgarden, "Simple versus optimal mechanisms", EC 2009, Theorem 5.1 (§5), for comparison only: the same constant, for independent regular densities (§2) and ex post truthful, individually rational mechanisms with nonnegative payments; the statement here is a different, benchmark form.
