# Generating invalid computation histories with delay blocks

The reduction in Proposition 14 takes a Turing machine $T$ and seeks an automaton with delay blocks $A_T$ whose untimed outputs are exactly the words that are **not** accepting computation histories of $T$. An accepting history has the form $w_0\#w_1\#\cdots\#w_n$, for $n\ge 0$. Each block encodes one configuration, with the state marking the head position. The first configuration is initial on some input, the last is accepting, and each successive pair is one move of $T$. The delimiter $\#$ is separate from the state and tape symbols.

## Construction to specify

The proof separates four errors: malformed blocks or delimiters, a noninitial first block, a nonaccepting last block, or an adjacent pair that is not a legal step. It treats the first three languages as regular, using constant delays $3,4,5$ for their respective branches, and takes their union with a fourth branch.

For that fourth branch, the authors describe outputting a prefix at time $0$, a chosen configuration at time $0$ and its purported successor at time $1$, then a suffix at time $2$. Their two-symbol lookahead in the first configuration is used to choose an incompatible symbol in the second. A full expansion should specify the configuration encoding and the finite control for this branch. It should verify that every otherwise well-formed history with a bad step is generated, that no accepting history is generated, and that the automaton is obtained effectively from $T$.

## Depends on

- [The single-tape Turing machine for computation histories](computation-history-machine.md)
- [Accepting computation histories and legal steps](accepting-computation-history.md)
- [Untimed output language of a delay-block automaton](untimed-output-language.md)

## Proof depends on

- [Regular automata as zero-delay automata](zero-delay-simulation.md)
- [Untimed delay-block languages are closed under union](untimed-union.md)

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, [*Finite automata with time-delay blocks*](https://doi.org/10.1145/2380356.2380370), EMSOFT 2012; [extended version](https://arxiv.org/abs/1207.7019v4), §5.1, proof of Proposition 14, four conditions and the description of the fourth branch on pp. 15–16.
