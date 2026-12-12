# Nearly deterministic pushdown automata

Let $A=(\Sigma,\Gamma,Q,S,\delta,F)$ be a pushdown automaton. Here $\Sigma$ is the finite input alphabet, $\Gamma$ the finite stack alphabet, $Q$ the finite state set, $S$ and $F$ the initial and final state sets, and $\delta$ the transition relation. Each transition consumes one input letter. A run starts with an empty stack in an initial state and accepts if it ends with an empty stack in a final state.

The automaton is **nearly deterministic** if $|S|=1$ and $\delta$ can be written as $\delta_1\cup\delta_2$ with the following properties:

- $\delta_1$ is a function of the current state, input letter and top stack symbol (or empty-stack marker), with values given by a next state and a replacement stack word.
- In **every accepting run** of $A$, exactly one step uses a transition from $\delta_2$.

## Depends on

- [Automata and accepting runs for language edit distance](edit-distance-between-languages.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger, R. Ibsen-Jensen and J. Otop, [“Edit Distance for Pushdown Automata,” *Logical Methods in Computer Science* 13(3:23), 2017](https://lmcs.episciences.org/3927/pdf#page=22), §2.1 (pushdown automata and runs) and Definition 5.1, p. 22.
