# Bounded storage for reports on reverse runs

Suppose every configuration reachable from the initial zero counters of a four-counter lossy machine has total counter sum at most $K$. In the rational reverse-run reporting game there is a winning controller for Bob using two banks of $K+2$ timestamp clocks and two syntax clocks, with finite control depending on $K$ and the machine. This is an existence statement for a given bound, not an algorithm for finding $K$.

Store the first $K+2$ counter occurrences of the current block, with labels. At its closing delimiter discard the exempt increment occurrence if applicable, and retain up to the first $K+1$ required occurrences for comparison with the next block. Ignore later occurrences for this comparison only. Report the first syntax failure, or, on a passing step, a gap containing a missing retained copy as soon as that gap closes.

## Depends on

- [Rational unit intervals for reverse counter runs](rational-unit-intervals-for-reverse-counter-runs.md)
- [Two clocks for reports of a missing copy](two-clocks-for-reports-of-a-missing-copy.md)
- A controller is a total deterministic finite-state transducer with finitely many clocks initially zero. Each input letter advances the clocks by the elapsed time, tests Boolean combinations of comparisons of clocks and clock differences with integers, outputs one reply and resets selected clocks. There are no silent moves.

## Proof depends on

- Comparing the age of a stored occurrence with one tests whether its translated time is earlier than, equal to or later than the current timestamp.
- A suffix of a reverse candidate satisfying its copy conditions down to the initial configuration describes a reachable configuration at its first block.

## Expansion

Check the controller model in the source. Use one bank to compare while storing the next block in the other. Prove completeness from the empty last block backwards, not by bounding arbitrary input blocks in advance.

## Sources

- R. Piórkowski, *Tame the Infinite: Simplification Problems for Infinite-State Systems*, PhD thesis, University of Warsaw (2022), for the rational-time synthesis problem. The construction here is derived separately.
