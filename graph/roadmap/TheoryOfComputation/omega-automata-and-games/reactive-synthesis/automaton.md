# Automaton

A register automaton over a set $\alpha$ of labels, with states $0, \dots, n-1$ and registers
$0, \dots, r-1$: an initial state $q_0$, a set $\delta$ of transitions $(q, \sigma, \phi, A, q')$,
each with a source state, a label, a test over the registers, a set of registers to assign and a
target state, a bound $d$, and a priority function $c$ sending each state to a number in
$\{1, \dots, d\}$.
