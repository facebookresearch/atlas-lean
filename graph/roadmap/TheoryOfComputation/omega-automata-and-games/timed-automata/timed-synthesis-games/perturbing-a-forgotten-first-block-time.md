# Perturbing a forgotten first-block time

If a four-counter lossy machine has infinitely many configurations reachable from the initial zero counters, then for every deterministic controller with $k$ clocks in the rational reverse-run reporting game there is a play won by Alice. It suffices to consider a correctly timed finite reverse run whose first block has more than $k+1$ counter occurrences, and a second word differing only by a rational perturbation of one required time in that block. Both words admit identical infinite continuations after the closing marker.

## Depends on

- [Rational unit intervals for reverse counter runs](rational-unit-intervals-for-reverse-counter-runs.md)
- [Two clocks for reports of a missing copy](two-clocks-for-reports-of-a-missing-copy.md)
- A controller is a total deterministic finite-state transducer with finitely many clocks initially zero. Each input letter advances the clocks by the elapsed time, tests Boolean combinations of comparisons of clocks and clock differences with integers, outputs one reply and resets selected clocks. There are no silent moves.

## Proof depends on

- With finite control and four counters, bounded total counter sum allows only finitely many configurations.
- At most $k$ distinct last reset times are stored in $k$ clocks. All clock values at time $t$ have the form $t-s$ for a last reset time $s$, using zero initially.
- An open rational interval contains a rational outside any prescribed finite set.

## Expansion

Check the allowed controller guards against the source. Preserve the strict order in the first unit interval and compare the last reset times immediately after its closing delimiter. Include diagonal guards in the argument.

## Sources

- R. Piórkowski, *Tame the Infinite: Simplification Problems for Infinite-State Systems*, PhD thesis, University of Warsaw (2022), for the rational-time synthesis problem. The construction here is derived separately.
