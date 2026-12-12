# Every context-free language is a projection of a visibly pushdown language

Let $\Sigma$ be a finite alphabet. For every [context-free language](../grammars-and-pushdown-automata/context-free-languages.md) $L \subseteq \Sigma^*$ there is a [visibly pushdown language](visibly-pushdown-automata.md) $L'$ over the pushdown alphabet
$\langle \Sigma \times \{c\}, \Sigma \times \{r\}, \Sigma \times \{\ell\} \rangle$ such that $L = h(L')$, where the word homomorphism $h$ erases the second component, $h(a,s)=a$.

Choose a pushdown automaton for $L$ in [real-time unit-stack normal form](real-time-unit-stack-normal-form-for-context-free-languages.md). Relabel every transition on $a$ that pushes by $(a,c)$, every one that pops by $(a,r)$, and every one that leaves the stack unchanged by $(a,\ell)$. The resulting visibly pushdown automaton accepts exactly the words of $L$ annotated by the stack operation used at each step. Erasing those annotations therefore maps its language onto $L$.

## Depends on

- [Visibly pushdown automata and visibly pushdown languages](visibly-pushdown-automata.md)
- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)

## Proof depends on

- [Real-time unit-stack normal form for context-free languages](real-time-unit-stack-normal-form-for-context-free-languages.md)

## Sources

- R. Alur and P. Madhusudan, "Visibly pushdown languages", *Proceedings of the 36th ACM STOC*, 2004; full version of August 2005, whose numbering is cited, <https://www.cis.upenn.edu/~alur/Stoc04.pdf>: Section 2.1, Proposition 1 (embedding context-free languages as VPLs) with its proof, pp. 4–5.
- R. Alur and P. Madhusudan, "Adding nesting structure to words", *Journal of the ACM* 56(3), 2009, author copy <https://www.cis.upenn.edu/~alur/Jacm09.pdf>: Theorem 5.2 (relation between CFLs and VPLs) with its proof, pp. 26–27.
