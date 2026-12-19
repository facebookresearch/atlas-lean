# The polynomial simulator is identically zero exactly when the target is unreachable

Let a two-counter machine have states $1,\ldots,n$, start at $(1,0,0)$ and have target state $n$. Use the one-state, six-register automaton that reads its transition words, with a nullary end marker and one unary symbol per transition. At the root its output is the witness $w$ multiplied by the state selector for the **target** evaluated at the current state register $q$. This is an output in $\mathbb Q[x]$, defined on every transition word, valid or not.

The automaton computes the constant zero function on these words if and only if no configuration $(n,c_1,c_2)$ is reachable from $(1,0,0)$. The target counters are unrestricted.

**Proof sketch.** In Lemma 19 the witness excludes invalid runs. On a valid run the state register records its last state, and the target selector is nonzero exactly at $n$. Thus a word gives a nonzero output exactly when it describes a run ending in the target state.

## Depends on

- [Two-counter machines with a total zero-test table](zero-tested-two-counter-table.md)
- [The six-register transition simulation and its state selectors](six-register-transition-simulation.md)
- [The output relation at the root](semantics.md)

## Proof depends on

- [The witness register detects valid counter-machine runs](transition-word-validity-witness.md)

## Sources

- A. Boiret, R. Piórkowski and J. Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, §4, p. 48:13, the output condition in the paragraph before Lemma 19 and Lemma 19 itself.
