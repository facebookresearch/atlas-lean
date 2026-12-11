# Timed Büchi emptiness is PSPACE-complete

This page is about the computational complexity of deciding whether a timed Büchi automaton, given as input, accepts any timed word at all.

Let $\mathcal{A}$ be a timed automaton with locations $S$, initial locations $S_0$, clocks $C$ and edges $(s, s', a, \lambda, \delta)$ carrying a clock constraint $\delta$ and a set $\lambda \subseteq C$ of clocks to reset. A *timed Büchi automaton* is such an $\mathcal{A}$ with a set $F \subseteq S$ of accepting locations. Its language is the set of timed words, infinite sequences of letters paired with a strictly increasing, unbounded sequence of times, over which $\mathcal{A}$ has a run whose locations lie in $F$ infinitely often.

**Theorem.** Deciding emptiness of the language of a timed Büchi automaton, given the automaton as input, is a decision problem, and it is PSPACE-complete.

## Depends on

None.

## Proof depends on

- [Clock regions of timed automata](clock-regions-of-timed-automata.md)
- [Region automaton of a timed automaton is finite](region-automaton-of-a-timed-automaton-is-finite.md)
- [Region search decides timed Büchi emptiness](region-search-decides-timed-b-chi-emptiness.md)

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994: Theorem 4.17.
