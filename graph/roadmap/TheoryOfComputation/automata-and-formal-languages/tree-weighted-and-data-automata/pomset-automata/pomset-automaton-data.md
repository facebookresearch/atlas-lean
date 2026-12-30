# Pomset automaton data

Fix sets $\Sigma$ of letters and $Q$ of states. A **pomset automaton** on these sets
specifies the accepting states $F\subseteq Q$, the sequential transition function
$\delta:Q\times\Sigma\to Q$, and the parallel transition function $\gamma:Q\times Q\times Q\to Q$.
Both functions are total. The first argument of $\gamma$ is the origin of a fork, and the
second and third arguments are the starting states of its two branches, in that order.

The data do not name a start state or impose a finiteness or nonemptiness condition on
$Q$ or $\Sigma$. The automaton is finite when $Q$ is finite.

## Related topics

- [Pomset automaton traces](pomset-automaton-traces.md)
- [Language accepted at a state of a pomset automaton](pomset-automata-and-series-parallel-rational-lan.md)

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, [On series-parallel pomset languages: rationality, context-freeness and automata](https://arxiv.org/abs/1812.03058v2), *J. Log. Algebr. Methods Program.* 103 (2019), 130–153, version 2, Definition 3.1.
