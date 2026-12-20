# Wire values after a gate prefix

For a Boolean input of length $m$ and $s$ ordered
gates, the first $m$ wires hold the input and each new wire holds its gate table evaluated on
two predecessors. The output can designate any wire, including an input wire.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1, Proposition 7.8, pp. 218–219; The source uses circuit tests; here a prefix evaluator records every input and previously computed gate value for reuse.
