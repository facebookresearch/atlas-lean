# Rational unit intervals for reverse counter runs

Use the marked reverse word of a four-counter machine, initially at its designated location with all counters zero. A candidate has the same syntax but the adjacent valuations need not yet satisfy the lossy steps. Require the instruction locations to chain in reverse order, the source of the last instruction to be the initial location and the last block to be empty. With no instructions allow just the two markers. Timestamp the opening marker at zero, each instruction and the closing marker one unit after the preceding delimiter. Place the letters of each valuation block at strictly increasing rational times strictly between its two delimiters.

For adjacent blocks $i,i+1$ the intervening instruction acts from $i+1$ to $i$. For each counter take its occurrences in block $i$ as **required** and those in block $i+1$ as **eligible**, with these changes for the operated counter:

- Increment: omit the first required occurrence if present.
- Decrement: require at least one occurrence in block $i+1$ and omit its first occurrence from the eligible ones.
- Zero test: require no occurrence in block $i$.

The two presence or absence requirements are part of the syntax. The copy condition asks that each required occurrence at time $t$ have an eligible occurrence at $t+1$ for the same counter. The untimed candidate represents a lossy run if and only if some such rational timing satisfies all copy conditions.

## Depends on

- [Marked reverse run words for timed synthesis](marked-reverse-run-words-for-timed-synthesis.md) for the marker, instruction and block order.
- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md) with losses before and after a reliable instruction.

## Proof depends on

- Strict order makes translation by one injective on distinct times.
- Between two distinct rationals one can place any prescribed finite number of rationals in increasing order.

## Expansion

Check the loss and marker conventions against the source. Starting at the first block, preserve the order of required letters in choosing their copies. Insert all unmatched eligible letters and any omitted decrement letter into the gaps.

## Sources

- R. Piórkowski, *Tame the Infinite: Simplification Problems for Infinite-State Systems*, PhD thesis, University of Warsaw (2022), for the rational-time synthesis problem. The construction here is derived separately.
