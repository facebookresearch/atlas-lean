# Every context-free language is a projection of a visibly pushdown language

Let $\Sigma$ be a finite alphabet. For every [context-free language](../grammars-and-pushdown-automata/context-free-languages.md) $L \subseteq \Sigma^*$ there is a [visibly pushdown language](visibly-pushdown-automata.md) $L'$ over the pushdown alphabet
$\langle \Sigma \times \{c\}, \Sigma \times \{r\}, \Sigma \times \{\ell\} \rangle$ such that $L = h(L')$, where the word homomorphism $h$ erases the second component, $h(a,s)=a$.

For $L\setminus\{\varepsilon\}$ choose a real-time pushdown automaton, and use a fresh initial state that is final exactly when $\varepsilon\in L$. As in the source, put its input-reading transitions in a form that pushes one stack symbol, pops one stack symbol or leaves the stack unchanged, and use final-state acceptance with no condition on the final stack.

Such transitions may inspect the old top stack symbol. Before relabeling them, use the source's top-tracking conversion: store the current top in the control state and use the visibly pushdown stack alphabet $(\Gamma\times\Gamma)\cup\{\bot\}$, whose paired symbols record the old and new tops across a push. A pop restores the old top from the pair. The pushdown automaton's initial stack symbol is initially recorded in the control state while the visibly pushdown stack contains only $\bot$; popping that initial symbol is simulated by a return transition that reads but does not pop $\bot$ and changes the recorded top to empty. Thus a call transition no longer needs to inspect the visibly pushdown stack.

Relabel every transition on $a$ that pushes by $(a,c)$, every one that pops by $(a,r)$, and every one that leaves the stack unchanged by $(a,\ell)$. The resulting visibly pushdown automaton accepts exactly the words of $L$ annotated by the stack operation used at each step. Erasing those annotations therefore maps its language onto $L$.

## Depends on

- [Visibly pushdown automata and visibly pushdown languages](visibly-pushdown-automata.md)
- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)
- [Language accepted by final state](../../../ComputerScience/program-logics-and-verification/testing-and-runtime-verification/supervisory-control-of-discrete-event-systems/accepts-by-final-state.md)

## Proof depends on

- [Real-time pushdown automata recognize the proper context-free languages](real-time-pushdown-automata-recognize-proper-context-free-languages.md)

## Sources

- R. Alur and P. Madhusudan, "Visibly pushdown languages", *Proceedings of the 36th ACM STOC*, 2004; full version of August 2005, whose numbering is cited, <https://www.cis.upenn.edu/~alur/Stoc04.pdf>: Section 2.1, Definition 1 and the top-tracking observation, p. 4; Proposition 1 and its proof, p. 5.
- R. Alur and P. Madhusudan, "Adding nesting structure to words", *Journal of the ACM* 56(3), 2009, author copy <https://www.cis.upenn.edu/~alur/Jacm09.pdf>: Theorem 5.2 and its proof, pp. 26–27.
