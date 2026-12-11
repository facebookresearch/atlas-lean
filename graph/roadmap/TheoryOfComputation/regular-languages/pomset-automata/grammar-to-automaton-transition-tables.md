# Transition tables for the automaton of a pomset grammar

Let $G=\langle\Gamma,S,R\rangle$ be a context-free pomset grammar over a finite alphabet $\Sigma$. Here $\Gamma$ is the finite set of nonterminals, $S\in\Gamma$ the start symbol, and $R$ a finite set of productions. Each right-hand side is a term built from nonterminals, letters and $\epsilon$ by sequential and parallel products.

In the grammar-to-automaton construction, let $\mathcal T$ be the set of subterms of the right-hand sides in $R$. The state set of the pomset automaton $A_G$ is $\Gamma\cup\mathcal T\cup\{\top,\bot\}$, where $\top$ and $\bot$ are the two additional states. The construction gives the sequential and parallel transitions, assigning $\bot$ to every unspecified value.

## Depends on

- [Pomset automata and their sequential and parallel transitions](pomset-automata-and-series-parallel-rational-lan.md)

## Proof depends on

None.

## Expansion

Separate the transition tables on letters, parallel subterms, sequential subterms and productions from the argument that runs from $S$ correspond to derivations from $S$. Follow the construction in the proof of Theorem 6.1; its language equality is the [grammar-to-automaton direction](exists-finite-pa-of-grammar.md). In spelling out the reduction for Corollary 6.2(i), account for the requirement that the two input states belong to the same automaton.

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, “On series-parallel pomset languages: Rationality, context-freeness and automata,” *Journal of Logical and Algebraic Methods in Programming* 103 (2019), 130–153, [doi:10.1016/j.jlamp.2018.12.001](https://doi.org/10.1016/j.jlamp.2018.12.001). [arXiv:1812.03058v2](https://arxiv.org/abs/1812.03058v2), §6, definition of a context-free pomset grammar immediately before Theorem 6.1 and the grammar-to-automaton construction in its proof.
