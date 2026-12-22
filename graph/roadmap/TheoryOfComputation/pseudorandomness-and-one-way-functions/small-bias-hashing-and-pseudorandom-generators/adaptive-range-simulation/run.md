# Execution on a binary tape

A request consumes the first block of $w$ bits. On a
successful draw, run the selected child on the remaining independent blocks; otherwise end
with a timeout. A completed leaf consumes no bits, even when there are unused tape blocks.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Problem 2.2, p. 41, asks for simulation by fair bits. This evaluator fixes a single deterministic tape-to-transcript map for the adaptive interaction.
