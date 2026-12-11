# Functionality and cheat detection in the two-counter encoding

Let $M$ be a [deterministic two-counter machine](../../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) with initial state $s_I$ and final state $s_F$. The Sum- or Avg-automaton encoding $M$ in §5.1 of Filiot, Gentilini and Raskin is [functional](../functional-iff.md): any two accepting runs on the same word have the same value.

The controller supplies instructions of $M$ and can stop with $\dashv$. On the environment's initial letter `go`, the automaton branches nondeterministically, with weight $0$, into the following gadgets:

- For each counter $i$, the **positive-cheat gadget** counts its increments with weight $-1$ and its decrements with weight $1$. After a zero test on $i$, the environment can signal `cheatCi+`. Only the observing run survives the signal. If the test declared a positive counter to be zero, that run has negative weight up to the signal and finishes with weight at most zero on $\dashv$.
- For each counter $i$, the **negative-cheat gadget** counts its increments with weight $1$ and its decrements with weight $-1$. After a decrement on $i$, the environment can signal `cheatCi-`. If the counter was zero before the decrement, only the run in this gadget survives the signal, with negative weight up to the signal.
- The **structural-cheat gadgets** check that the first instruction starts at $s_I$ and that the target of one instruction is the source of the next. The environment can signal a mismatch at state $s$ with `cheatR:s`.
- In the **neutral gadget**, the environment plays `go`. After an instruction leading to $s_F$, the controller can stop with $\dashv$. For an accepting run trace followed by $\dashv$ without a cheat signal, this is the only gadget with an accepting run, and its weight is strictly positive.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Functional weighted automata and quantitative language realizability](functional-weighted-automata-and-quantitative.md)

## Proof depends on

- [Functionality, run by run](../functional-iff.md)

## Sources

- E. Filiot, R. Gentilini and J.-F. Raskin, “Quantitative languages defined by functional automata,” *Logical Methods in Computer Science* 11(3:14), 2015, [doi:10.2168/LMCS-11(3:14)2015](https://doi.org/10.2168/LMCS-11(3:14)2015). [Journal text](https://arxiv.org/pdf/1111.0862v4#page=17), §5.1, “The encoding,” pp. 17–20, Figures 2–6; proof of Theorem 5.1, p. 21, case (1).
