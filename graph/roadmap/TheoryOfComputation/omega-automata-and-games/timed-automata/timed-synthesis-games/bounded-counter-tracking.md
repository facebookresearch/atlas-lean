# Tracking bounded counter encodings with resetting clocks

Consider the four-counter encoding used by Lasota, Lehaut, Parreaux and Piórkowski. Timer first emits a finite pool of timestamps and then a path of machine instructions starting at the initial location. A timestamp's fractional part identifies a token. For a given counter, a fractional part is *active* if, since the last zero test on that counter, its most recent use on that counter was an increment. Initially there are no active parts. An increment must use an inactive part, a decrement an active one. A zero test clears the counter, as in the free-test semantics. The value represented by a counter is the number of its active parts.

For a nonnegative integer $k$, the Monitor controller constructed in §6 uses $4k$ clocks that reset at one. On every correctly encoded prefix for which no counter has exceeded $k$, it continues without a challenge. In its finite control it marks exactly as many clocks active for each counter as the counter's value. These clocks store the distinct active fractional parts for that counter: the clock storing $f$ reads zero at timestamps with fractional part $f$.

## Proof idea

The controller reserves $k$ clocks per counter. It ignores the initial pool. On a correct increment it resets a free clock and marks it active. On a correct decrement it removes the mark from the matching clock; a zero test clears all marks for that counter. The source proves the invariant by induction on the instruction prefix.

## Depends on

- [Clocks that reset when they reach one](one-resetting-clocks.md)
- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md) (the encoding here uses the free-test semantics described above).

## Proof depends on

None.

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §4 (free tests), §6, pp. 64:14 and 64:17–18 (active fractions, the controller in Theorem 15 and the invariant in Lemma 16).
