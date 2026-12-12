# Real-time unit-stack normal form for context-free languages

Let $\Sigma$ be a finite alphabet. Every [context-free language](../grammars-and-pushdown-automata/context-free-languages.md) $L \subseteq \Sigma^*$ is accepted by a nondeterministic [pushdown automaton](../grammars-and-pushdown-automata/pushdown-automata/pda.md) with finite state and stack alphabets such that:

- it has no $\varepsilon$-transitions, so every transition consumes one input letter;
- every transition pushes one stack symbol, pops one stack symbol or leaves the stack unchanged; and
- it accepts by final state, with no condition on the final stack.

If the empty word belongs to $L$, an initial state can be final. The same-length augmentation in Alur and Madhusudan's proof uses one tagged transition for each input letter, so the normal-form automaton has no transition that consumes no input.

## Depends on

- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)
- [Pushdown automaton](../grammars-and-pushdown-automata/pushdown-automata/pda.md)

## Proof depends on

- [Context-free languages are accepted by pushdown automata](../grammars-and-pushdown-automata/pushdown-automata-and-context-free-grammars/exists-pda-accepts.md)

## Sources

- R. Alur and P. Madhusudan, "Adding nesting structure to words", *Journal of the ACM* 56(3), 2009, author copy <https://www.cis.upenn.edu/~alur/Jacm09.pdf>: proof of Theorem 5.2, pp. 26–27, which assumes without loss of generality final-state acceptance and at most one pushed or popped stack symbol on each input-reading transition.
- R. Alur and P. Madhusudan, "Visibly pushdown languages", *Proceedings of the 36th ACM STOC*, 2004; full version of August 2005, <https://www.cis.upenn.edu/~alur/Stoc04.pdf>: proof of Proposition 1, p. 5.
