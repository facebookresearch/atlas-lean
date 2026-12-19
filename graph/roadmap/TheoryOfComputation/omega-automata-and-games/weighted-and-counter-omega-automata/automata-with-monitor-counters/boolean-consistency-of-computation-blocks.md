# Boolean consistency of encoded two-counter computations

Let $M$ be a deterministic two-counter machine with finite state set $Q$, initial state $q_I$ and final state $q_f$. A configuration consists of a state $q$ and two natural-number counter values $x,y$. Its encoding is $q1^x2^y$. The alphabet consists of $Q$ and four distinct new symbols: $1$, $2$, `#` and `$`. A computation block lists configurations separated by `#`; `$` separates blocks.

The **Boolean consistency check** on a proposed infinite input tests the block syntax above and the following conditions:

1. For each adjacent pair $q1^x2^y$, $q'1^{x'}2^{y'}$ within a block, the machine's transition from $q$ with the indicated zero or positive status of each counter has target state $q'$.
2. Every block starts in $(q_I,0,0)$ and ends in $(q_f,0,0)$.
3. The word contains infinitely many block separators `$`.

The first test reads only the presence or absence of $1$ and $2$ and the state symbols. It does not check whether $x'$ and $y'$ are the counter values prescribed by the instruction. This is the distinction between conditions (C1) and (C2) in the reduction.

## Depends on

This node has no prerequisites.

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger and J. Otop, [“Quantitative Automata under Probabilistic Semantics”](https://arxiv.org/pdf/1604.06764v4), *Logical Methods in Computer Science* 15(3):16 (2019), proof of Theorem 5.1, pp. 16:16–17 (configuration alphabet and conditions (C1-1)–(C1-3)).
