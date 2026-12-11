# End-marked linear bounded automaton

An *end-marked linear bounded automaton* is a nondeterministic single-tape Turing machine with finite state set $Q$, initial state $q_0$, accepting states $F\subseteq Q$, and finite tape alphabet $\Gamma$ containing distinct left and right markers $\alpha,\beta$.

In the convention used here, an input is a word $x\in(\Gamma\setminus\{\alpha,\beta\})^*$. The initial tape is $\alpha x\beta$, the head scans $\alpha$, and the state is $q_0$. Even the empty input has two tape cells, one for each marker. A configuration records the tape contents from marker to marker, the current state, and the head position. One step applies a rule of the finite transition table at the scanned cell: it updates the state and scanned symbol and moves the head. The end markers remain unchanged, do not occur in the interior, and the head cannot move outside them. The machine accepts $x$ if some finite run from its initial configuration reaches a state in $F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, §9.3, “Linear bounded automata,” p. 225 (initial configuration, end-marker restrictions, and acceptance by a final state).
- P. Barceló, D. Figueira and L. Libkin, “Graph Logics with Rational Relations,” *Logical Methods in Computer Science* 9(3), paper 1 (2013), [arXiv:1304.4150v2](https://arxiv.org/abs/1304.4150v2), §5.1, p. 13 (input alphabet and configuration convention).
