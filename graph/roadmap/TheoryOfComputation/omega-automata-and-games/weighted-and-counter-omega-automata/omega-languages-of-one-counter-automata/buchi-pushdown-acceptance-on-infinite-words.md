# Büchi acceptance by a pushdown automaton on infinite words

A Büchi pushdown automaton has a finite state set $Q$, a finite input alphabet $X$, a finite stack alphabet $\Gamma$, an initial state $q_0$, an initial stack symbol $Z_0$ and a set $F\subseteq Q$ of designated states. Given the current state, an input letter or the empty word, and the top stack symbol, a transition chooses from a finite set of pairs consisting of a new state and a finite string replacing that stack symbol.

A run on $w\in X^\omega$ starts in $(q_0,Z_0)$. It is *complete* if its successive input labels, concatenated with the empty labels omitted, give the entire word $w$. The accepted language $L(P)$ of the automaton $P$ consists of the words with a complete run in which some state in $F$ occurs infinitely often. Thus an infinite sequence of empty-input moves after only a finite prefix does not accept an infinite word. A context-free $\omega$-language is a language accepted by such an automaton.

## Depends on

- [Pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, “Borel Hierarchy and Omega Context Free Languages,” *Theoretical Computer Science* 290 (2003), 1385–1405; [arXiv:1101.3443v1](https://arxiv.org/abs/1101.3443v1), Definitions 2.4–2.5 (complete runs and Büchi acceptance) and 2.9 with Theorem 2.8 (context-free $\omega$-languages).
