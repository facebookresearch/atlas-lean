# Determinizing the automata of negative membership tests

This proof obligation concerns the cost of materializing a deterministic automaton for a negative membership literal, before complementing its accepting set. The input in Lin and Barceló’s Step 1 is a letter-labelled nondeterministic finite automaton over a finite alphabet, not a deterministic automaton.

## Expansion

Account for the effective subset construction of Vardi’s Proposition 4. If the NFA has state set $Q$, initial states $I$ and final states $F$, the DFA starts in the single subset $I$. On a letter $a$, the successor of a subset $T$ is the union of the $a$-successors of the states in $T$. A subset is accepting exactly when it meets $F$. The construction preserves the language and uses the full power set of $Q$: for $n$ input states there are $2^n$ possible subset states, including the empty subset. This is a bound for one determinization, not the size of the entire normalized constraint.

## Depends on

- [Encoded NFA](../encoded-finite-automata/encoded-nfa.md)
- [Encoded DFA](../encoded-finite-automata/encoded-dfa.md)

## Proof depends on

None.

## Sources

- M. Y. Vardi, “An automata-theoretic approach to linear temporal logic”, in *Logics for Concurrency: Structure versus Automata*, LNCS 1043, Springer, 1996, pp. 238–266, [author’s version](https://www.cs.rice.edu/~vardi/papers/banff94rj.pdf), §2.1, Proposition 4 and the paragraph following its proof (effective subset construction and exponential state count).
- A. W. Lin and P. Barceló, [“String solving with word equations and transducers: towards a logic for analysing mutation XSS”](https://doi.org/10.1145/2837614.2837641), POPL 2016, pp. 123–136, [full version](https://arxiv.org/abs/1511.01633v1), §4.2.1, Step 1 (the negative regular literals).
