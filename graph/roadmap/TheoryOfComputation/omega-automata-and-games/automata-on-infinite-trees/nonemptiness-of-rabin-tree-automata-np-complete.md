# Nonemptiness of Rabin tree automata is NP-complete

Deciding whether a given [Rabin tree automaton](infinite-tree-automata-model/rabin-tree-automata/rabin-tree-automaton.md) accepts some infinite tree, that is, whether its [language](infinite-tree-automata-model/rabin-tree-automata/language.md) is nonempty, is [NP-complete](../../complexity-classes/mahaney-s-theorem/npcomplete.md). The automaton is given by its states, its transition relation and its accepting pairs, and its size is the total size of these.

## Depends on

- [Rabin Tree Automaton](infinite-tree-automata-model/rabin-tree-automata/rabin-tree-automaton.md)
- [Language](infinite-tree-automata-model/rabin-tree-automata/language.md)
- [NP-complete decision problems](../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Nonemptiness of a Rabin tree automaton as a finite Rabin game](nonemptiness-of-a-rabin-tree-automaton-as-a-rabin-game.md)
- [Solving Rabin games is NP-complete](../muller-rabin-and-streett-games/solving-rabin-games-is-np-complete.md)
- [3SAT is NP-hard](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-hard.md)

## Sources

- E. A. Emerson and C. S. Jutla, "The complexity of tree automata and logics of programs", *SIAM Journal on Computing* 29(1) (1999) 132–158, <https://doi.org/10.1137/S0097539793304741> (journal version of the paper in *Proceedings of the 29th IEEE FOCS*, 1988): Theorem 4.10 and its proof (membership by guessing a linear size model, hardness by a reduction from 3-SAT).
- W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997; numbering of the preprint): the remarks after the proof of Theorem 6.18, crediting the NP-completeness to Emerson and Jutla (1988).
