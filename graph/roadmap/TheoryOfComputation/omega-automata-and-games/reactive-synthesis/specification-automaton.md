# Specification Automaton

A specification automaton over the input labels $\Sigma_i$ and the output labels $\Sigma_o$:
a register automaton over $\Sigma_i \sqcup \Sigma_o$ whose states are split into input states and
output states, whose initial state is an input state, and each of whose transitions either reads
an input label and goes from an input state to an output state, or reads an output label and
goes from an output state to an input state.
