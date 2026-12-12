# Totalization of deterministic timed automata

Every deterministic timed automaton $B$ over a finite alphabet $\Sigma$ can be transformed into a total deterministic timed automaton over $\Sigma$ recognizing $L(B)$. In the total automaton, for each location $p$ and letter $a$, the sets of nonnegative clock valuations defined by the guards of the outgoing $a$-rules at $p$ form a partition of the valuation space. It has exactly one run on each finite timed word, whether or not that run is accepting.

## Depends on

- [Deterministic timed recognizers](deterministic-recognizers.md)
- [Timed words, valuations and runs](reset-point-timed-automata.md)

## Proof depends on

None.

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4), *Logical Methods in Computer Science* 18(2), article 9 (2022), §5, p. 9:18, “Deterministic timed automata.”
