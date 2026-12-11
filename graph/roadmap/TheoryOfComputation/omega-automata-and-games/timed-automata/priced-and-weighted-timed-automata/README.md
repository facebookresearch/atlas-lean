# Priced and weighted timed automata

These timed automata and games accumulate costs along runs. [Bhave, Krishna and Trivedi](https://doi.org/10.4204/EPTCS.232.9) state in Theorem 2.1 that, for nonlinear prices, it is undecidable whether the infimum cost of reaching one location from another is at most a given budget. Their simulation in §3 instead asks whether there exists a finite run of cost exactly zero. The roadmap treats these as distinct conditions.

For linear waiting prices, cost-optimal reachability is PSPACE-complete. Theorem 2.2 gives the same classification when each location's waiting price is a piecewise-linear function of elapsed time alone, independent of the entry clock valuation. The breakpoints, values at those breakpoints, slopes and intercepts are all integers.

- [Reachability by a run of cost exactly zero](reachability-by-a-run-of-cost-zero.md)
- [Dyadic clock encoding of a counter](dyadic-clock-encoding-of-a-counter.md)
- [A clock guard tests an encoded counter for zero](zero-test-for-an-encoded-counter.md)
- [The zero-price delay for a counter increment](zero-price-delay-for-a-counter-increment.md)
- [The zero-price delay for a counter decrement](zero-price-delay-for-a-counter-decrement.md)
- [From two-counter reachability to a run of cost zero](two-counter-reduction-to-zero-cost-reachability.md)
- [The zero-budget infimum in the counter-machine reduction](zero-budget-infimum-in-the-counter-reduction.md)
- [Mean-payoff games on timed automata with three clocks are undecidable](mean-payoff-games-on-timed-automata-with-three.md)
- [Pareto domination for multi-priced timed automata is undecidable](pareto-domination-for-multi-priced-timed.md)
- [Priced timed automata with nonlinear prices](priced-timed-automata-with-nonlinear-prices.md)
- [Priced timed games with constrained-price, bounded-time and repeated reachability objectives](priced-timed-games-with-constrained-price-bounde.md)
- [The minus-infinity value problem for weighted timed games is undecidable](minus-infinity-value-of-weighted-timed-games.md)
- [The value problem for two-clock weighted timed games is undecidable](value-problem-for-two-clock-weighted-timed-games.md)
- [Weighted timed games](weighted-timed-games.md)
- [Winning priced timed games with negative prices is undecidable](winning-priced-timed-games-with-negative-prices.md)
