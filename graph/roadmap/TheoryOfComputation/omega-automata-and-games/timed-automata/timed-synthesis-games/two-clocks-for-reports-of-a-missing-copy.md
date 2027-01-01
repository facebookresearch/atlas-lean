# Two clocks for reports of a missing copy

Alice supplies a nondecreasing sequence of nonnegative rational timestamps and letters from the reverse candidate alphabet. Bob replies on each letter with silence, a syntax report or a gap report naming one of the four counters. Here silence is an output symbol. Only the prefix up to and including the first report or closing marker matters, whichever comes first. A report on the closing marker counts.

Use the following deterministic syntax checks. At each letter test marker and block order, counter order, strict timing after the opening marker, and the unit intervals of the rational candidate convention. At a delimiter check the completed block's zero-test and decrement requirements when applicable, the reverse chain of the instructions seen so far, and at the closing marker the initial location and empty last block. A syntax report is correct at the first failed check.

For a counter in a pair of adjacent blocks, include the two delimiters of the second block as sentinels in its list of eligible times. A gap report is correct at the right endpoint $v$ of two consecutive times $u,v$ in this list if some required time $t$ in the first block satisfies $u<t+1<v$. A report anywhere else for that counter is false. The opening delimiter of the second block is not a right endpoint for this pair.

One can effectively construct a nondeterministic two-clock timed Büchi automaton, reading a letter and reply on each transition, with these properties:

- On a prefix passing every syntax check up to and including the first report, Alice wins exactly for a false report.
- A first report of a syntax error at the first failed check prevents Alice from winning.
- On a complete syntactically valid candidate with no report, Alice wins exactly if some copy is missing. With neither report nor closing marker Alice does not win.

No other behaviour on malformed inputs is prescribed. All tests use integer constants.

## Depends on

- [Rational unit intervals for reverse counter runs](rational-unit-intervals-for-reverse-counter-runs.md)
- [Timed Büchi automata](../timed-buchi-automata.md) for resets and infinite acceptance, here with rational timestamps and integer guard constants.

## Proof depends on

- A finite control can record the preceding instruction, the last counter name and the presence of each counter in a block.
- In a sorted list with sentinels, an open interval between the sentinels contains no list entry exactly when it is contained in a closed gap between consecutive entries.
- Finite alternatives of nondeterministic automata can be chosen on the first input letter, reusing the same clocks across alternatives.

## Expansion

Check the acceptance convention against the source. For a false gap report guess two consecutive required times with sentinels and compare their translates with the reported gap. Keep syntax checking in a separate alternative.

## Sources

- R. Piórkowski, *Tame the Infinite: Simplification Problems for Infinite-State Systems*, PhD thesis, University of Warsaw (2022), for the rational-time synthesis problem. The construction here is derived separately.
