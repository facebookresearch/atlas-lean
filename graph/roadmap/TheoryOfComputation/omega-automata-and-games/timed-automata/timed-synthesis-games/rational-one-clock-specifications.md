# One-clock automata on rational timed words

In the timed synthesis model of Lasota, Lehaut, Parreaux and Piórkowski, an infinite word over a finite alphabet $S$ is a sequence $(a_i,t_i)_{i\geq 1}$ with $a_i\in S$ and $0=t_0\leq t_1\leq t_2\leq\cdots$, all timestamps rational. Several letters can occur at the same time, and time need not diverge.

A nondeterministic one-clock timed automaton has finitely many locations, sets of initial and accepting locations, and a clock $x$ initially equal to zero. An edge specifies a source, a letter, a guard, whether to reset $x$, and a target. A guard is a conjunction of tests $x\mathrel{\bowtie}n$, with $n$ a nonnegative integer and $\bowtie$ one of $<,\leq,=,\geq,>$. At event $i$, add $t_i-t_{i-1}$ to the clock, test the guard of an edge labelled $a_i$, and then reset the clock to zero if that edge calls for a reset.

Under Büchi acceptance the word is accepted if some run from an initial location visits accepting locations infinitely often. Under reachability acceptance it suffices that some finite prefix has a run ending in an accepting location. These are specifications of infinite words in both cases.

## Depends on

- [Timed Büchi automata and timed regular languages](../timed-buchi-automata.md) (transition and acceptance rules; the timestamp convention here is the one above).

## Proof depends on

None.

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §2, pp. 64:3–4 (valuations, guards, timed words, runs and both acceptance conditions).
