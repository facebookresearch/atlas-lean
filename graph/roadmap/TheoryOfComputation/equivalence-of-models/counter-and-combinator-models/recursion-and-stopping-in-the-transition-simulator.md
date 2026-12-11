# Recursion and stopping in the transition simulator

The transition simulator retains a continuation while it dispatches on the encoded state and scanned symbol. Its two outcomes have different destinations: another invocation of the simulator, or the continuation with the encoded final configuration.

## Expansion

Identify the recursive term for the transition table and its unfolding in the deterministic fragment. Separate the return to the continuation in the final state from dispatch to the successor in a nonfinal state. In particular, account for the return when the starting configuration is already final; a bound for each machine transition alone does not specify this case.

## Depends on

- [Scott encoding of a tape configuration](scott-encoding-of-a-tape-configuration.md)
- [Weak strategies on the deterministic λ-fragment](weak-strategies-on-the-deterministic-lambda-fragment.md)

## Proof depends on

This is an obligation to specify the recursive program and its stopping case.

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, p. 36 (the transition term, its case analysis and its continuation).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §2 (call-by-value fixpoint) and §5, Lemma 5.3 (transition table and final branch).
