# Linear ambiguity of a probabilistic automaton

In a [probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md), a run on a word $a_1\cdots a_n$ is a sequence of states $q_0,\ldots,q_n$. It is accepting if $q_0$ is the initial state, $q_n$ is an accepting state, and the product of the $n$ transition probabilities along the run is positive. For the empty word, the product is $1$ and the only possible accepting run consists of the initial state.

The automaton is *linearly ambiguous* if there are constants $C,D\ge 0$ such that the number of accepting runs on each word $w$ is at most $C|w|+D$. This includes automata with a uniform finite bound on all words.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Sources

- N. Fijalkow, C. Riveros and J. Worrell, “Probabilistic automata of bounded ambiguity”, *Information and Computation* 282 (2022), 104648, <https://doi.org/10.1016/j.ic.2020.104648>; [arXiv:2205.08175v2](https://arxiv.org/abs/2205.08175v2), §2, definitions of a run, acceptance and ambiguity.
