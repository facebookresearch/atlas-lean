# Ordered multi-pushdown automata and languages

An *$m$-ordered multi-pushdown automaton* ($m$-OMPA), for $m \ge 1$, is a finite-state input automaton equipped with $m$ stacks in a fixed order and a bottom marker $\bot$. A stack content is a word in $(\Gamma \setminus \{\bot\})^*\{\bot\}$, with its top at the left, and the empty stack is exactly $\bot$.

A transition that selects stack $j$ has a guard of the form $(\bot, \dots, \bot, A_j, \varepsilon, \dots, \varepsilon)$. The entries before $j$ test that the earlier stacks are empty; at $j$, either $A_j \in \Gamma$ is the top symbol to pop (possibly $\bot$ on an empty stack, with the replacement preserving the bottom-marker convention) or $A_j = \varepsilon$ means that nothing is popped; and the $\varepsilon$ entries after $j$ mean that the later stacks are not inspected. The transition may read an input letter or $\varepsilon$ and may push finite words onto the stacks. Consequently, from the all-empty configuration a move is legal only when its selected component is $\varepsilon$ or $\bot$, never when it requires a non-bottom stack symbol.

A word is accepted when a run starts in an initial state with every stack equal to $\bot$, consumes the word, and ends in a final state with every stack again equal to $\bot$. An *ordered multi-pushdown language* (OMPL) is a language accepted by some ordered multi-pushdown automaton. A one-stack OMPA is an ordinary pushdown automaton.

## Depends on

- [Pushdown automaton](../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 4, "Ordered Multi Pushdown Automata" (definition, configurations and acceptance).
