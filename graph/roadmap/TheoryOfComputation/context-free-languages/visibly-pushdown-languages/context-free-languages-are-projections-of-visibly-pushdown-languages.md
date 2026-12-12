# Every context-free language is a projection of a visibly pushdown language

Let $\Sigma$ be a finite alphabet. For every [context-free language](../grammars-and-pushdown-automata/context-free-languages.md) $L \subseteq \Sigma^*$ there is a [visibly pushdown language](visibly-pushdown-automata.md) $L'$ over the pushdown alphabet
$\langle \Sigma \times \{c\}, \Sigma \times \{r\}, \Sigma \times \{\ell\} \rangle$ such that $L = h(L')$, where the word homomorphism $h$ erases the second component, $h(a,s)=a$.

For $L\setminus\{\varepsilon\}$ choose the one-state real-time pushdown automaton obtained from a quadratic Greibach-normal-form grammar. It accepts by empty stack, and every transition consumes one input letter, reads and removes the current top stack symbol, and writes zero, one or two stack symbols. These three cases respectively decrease the stack height by one, leave it unchanged or increase it by one.

Such transitions may inspect the old top stack symbol. Before relabeling them, use the source's top-tracking conversion: store the current top in the control state and use the visibly pushdown stack alphabet $(\Gamma\times\Gamma)\cup\{\bot\}$, whose paired symbols record the pushed top and the symbol written beneath it. A pop restores the latter symbol from the pair. The pushdown automaton's current top is initially recorded in the control state while the visibly pushdown stack contains only $\bot$; popping the last pushdown stack symbol is simulated by a return transition that reads but does not pop $\bot$ and changes the recorded top to empty. Thus a call transition no longer needs to inspect the visibly pushdown stack.

Relabel every transition on $a$ that writes two stack symbols by $(a,c)$, every one that writes no stack symbol by $(a,r)$, and every one that writes one stack symbol by $(a,\ell)$. Make the control states whose recorded pushdown stack is empty final. A fresh initial control state behaves like the state recording the pushdown automaton's initial stack symbol and is final exactly when $\varepsilon\in L$; it is not reachable after the first transition. The resulting visibly pushdown automaton accepts exactly the words of $L$ annotated by the stack operation used at each step. Erasing those annotations therefore maps its language onto $L$.

## Depends on

- [Visibly pushdown automata and visibly pushdown languages](visibly-pushdown-automata.md)
- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)

## Proof depends on

- [Existence of reduced grammars](../grammars-and-pushdown-automata/elimination-of-empty-and-unit-productions/exists-reduced-grammar.md)
- [Real-time pushdown automata recognize the proper context-free languages](real-time-pushdown-automata-recognize-proper-context-free-languages.md)

## Sources

- J.-M. Autebert, J. Berstel and L. Boasson, "Context-Free Languages and Pushdown Automata", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer, 1997, pp. 111–174, doi:[10.1007/978-3-642-59136-5_3](https://doi.org/10.1007/978-3-642-59136-5_3): §3.2, Theorem 3.2, printed p. 126; and §5.1, the construction in the proof of Theorem 5.1, printed p. 142.
- R. Alur and P. Madhusudan, "Visibly pushdown languages", *Proceedings of the 36th ACM STOC*, 2004; full version of August 2005, whose numbering is cited, <https://www.cis.upenn.edu/~alur/Stoc04.pdf>: Section 2.1, Definition 1 and the top-tracking observation, p. 4; Proposition 1 and its proof, p. 5.
- R. Alur and P. Madhusudan, "Adding nesting structure to words", *Journal of the ACM* 56(3), 2009, author copy <https://www.cis.upenn.edu/~alur/Jacm09.pdf>: Theorem 5.2 and its proof, pp. 26–27.
