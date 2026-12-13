# A pushdown automaton and small finite automata enforce doubly exponential length

Let $\ell\geq 1$, let $\Gamma_1=\{0,1,\mathrm{inc},\mathrm{dec}\}$, and let $\Gamma_2$ be a finite alphabet disjoint from $\Gamma_1$. There are a pushdown automaton $A$ with three states and stack alphabet $\{0,1\}$ and $\ell$ deterministic finite automata $A_1,\ldots,A_\ell$, each with $O(\ell)$ states, over $\Gamma_1\cup\Gamma_2$, such that

$$
\left\{w\mathbin{\downarrow}_{\Gamma_2}:w\in L(A)\cap\bigcap_{i=1}^{\ell}L(A_i)\right\}
=\Gamma_2^{2^{2^\ell}}.
$$

Thus every word accepted by all these automata has exactly $2^{2^\ell}$ occurrences of letters from $\Gamma_2$, and every word of that length over $\Gamma_2$ is the projection of a jointly accepted word.

## Depends on

- [Language accepted by a pushdown automaton](../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/accepts.md)

## Proof depends on

None.

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Section 4.3, Claims 13–15, the definition of $L'_\ell$ between Claims 13 and 14, and Figures 3 and 4.
