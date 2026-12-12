# Transition tables for the automaton of a pomset grammar

Let $G=\langle\Gamma,S,R\rangle$ be a context-free pomset grammar over a finite alphabet $\Sigma$. Here $\Gamma$ is the finite set of nonterminals, $S\in\Gamma$ the start symbol, and $R$ a finite set of productions. Each right-hand side is a term built from nonterminals, letters and $\epsilon$ by sequential and parallel products.

In the proof of Theorem 6.1, $\mathcal T$ is the set of subterms of the right-hand sides in $R$. The displayed automaton has state set $Q=\Gamma\cup\mathcal T\cup\{\top,\bot\}$ and accepting set $F=\{\top,\epsilon\}$. The construction gives the sequential and parallel transitions, assigning $\bot$ to every unspecified value.

## Depends on

- [Pomset automata and their sequential and parallel transitions](pomset-automata-and-series-parallel-rational-lan.md)

## Proof depends on

- [Encoded context-free grammars](../../decision-procedures/encodings-of-context-free-grammars/encoded-cfg.md)
- [Language of an encoded grammar](../../decision-procedures/encodings-of-context-free-grammars/language.md)
- [Words as totally ordered pomsets](exists-word-iff.md)

## Expansion

- Check the accepting-set requirement $F\subseteq Q$ from Definition 3.1, including the case where $\epsilon$ does not occur as a production subterm. Separate the transition tables for letters, parallel and sequential subterms, and productions from the proof that runs from $S$ correspond to derivations from $S$ (the [grammar-to-automaton direction](exists-finite-pa-of-grammar.md)).
- For the reductions in Corollary 6.2, give a computable translation from an encoded word grammar $g$, with natural-number nonterminals and list-valued right-hand sides, to a pomset grammar with finitely many nonterminals. Prove that its pomset language is exactly $\{\iota(w):w\in L(g)\}$, where $L(g)$ is the word language of $g$ and $\iota(w)$ is the totally ordered pomset of the word $w$. For part (i), account for both input states in the same automaton.

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, “On series-parallel pomset languages: Rationality, context-freeness and automata,” *Journal of Logical and Algebraic Methods in Programming* 103 (2019), 130–153, [doi:10.1016/j.jlamp.2018.12.001](https://doi.org/10.1016/j.jlamp.2018.12.001). [arXiv:1812.03058v2](https://arxiv.org/abs/1812.03058v2), §§2.1 and 3 (words as pomsets and Definition 3.1); §6, definition of a context-free pomset grammar immediately before Theorem 6.1 and the grammar-to-automaton construction in its proof.
