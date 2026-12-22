# One two-input gate

With $m$ primary inputs and $i$ earlier gate outputs, each gate
specifies a four-entry Boolean truth table and two ordered wire indices below $m+i$. Both
indices may coincide and different gates may reuse a wire.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1, Proposition 7.8, pp. 218–219; The proof counts size-m circuits asymptotically; the four-bit gate table and ordered, reusable predecessor wires are the model chosen here.
