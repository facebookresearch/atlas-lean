# One-shot fuse circuits

A fuse circuit has a finite or countable set of wires. Once a wire turns on, it stays on. An AND gate has a finite set of input wires; an OR gate may have any set of inputs. Either gate may have any set of output wires. Gates may form cycles. There are no NOT gates.

Let $S_0$ be the wires on initially. The final set of wires on is the least set $S$ containing $S_0$ with the following two closure properties:

- If all inputs of an AND gate belong to $S$, all its outputs belong to $S$.
- If at least one input of an OR gate belongs to $S$, all its outputs belong to $S$.

This describes asynchronous operation: outputs need not turn on together, but every wire that becomes eligible to turn on must eventually do so.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Cairns, [Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three](https://doi.org/10.1137/16M1091964), *SIAM Journal on Discrete Mathematics* 32 (2018), 2636–2666; [arXiv:1508.00161v2](https://arxiv.org/abs/1508.00161v2), §2.1 (gates, update rule and least fixed point), following Moore and Nilsson.
