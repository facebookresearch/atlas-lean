# Every context-free language is a projection of a visibly pushdown language

For every [context-free language](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) $L$ over a finite alphabet $\Sigma$ there is a [visibly pushdown language](visibly-pushdown-automata.md) $L'$ over the pushdown alphabet
$\langle \Sigma \times \{c\}, \Sigma \times \{r\}, \Sigma \times \{\ell\} \rangle$ with $L = h(L')$.
Here $c$, $r$ and $\ell$ are distinct tags for calls, returns and local actions, and $h$ is the word homomorphism given by $h(a,s)=a$.

## Depends on

- [Visibly pushdown automata and visibly pushdown languages](visibly-pushdown-automata.md)
- [Context-free languages](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)

## Proof depends on

- [Context-free languages are accepted by pushdown automata](../../context-free-grammars-and-parsing/pushdown-automata-and-context-free-grammars/exists-pda-accepts.md)
- [Real-time stack acceptance with inspection only on pops](real-time-stack-acceptance-with-inspection-only-on-pops.md)

## Sources

- R. Alur and P. Madhusudan, "Visibly pushdown languages", *Proceedings of the 36th ACM STOC*, 2004; full version of August 2005, whose numbering is cited, <https://www.cis.upenn.edu/~alur/Stoc04.pdf>: Section 2.1, Proposition 1 (embedding context-free languages as VPLs) with its proof.
- R. Alur and P. Madhusudan, "Adding nesting structure to words", *Journal of the ACM* 56(3), 2009, author copy <https://www.cis.upenn.edu/~alur/Jacm09.pdf>: Theorem 5.2 (relation between CFLs and VPLs).
