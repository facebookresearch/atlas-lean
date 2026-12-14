# Nonemptiness of Rabin tree automata in time $(mn)^{O(n)}$

Whether a [Rabin tree automaton](infinite-tree-automata-model/rabin-tree-automata/rabin-tree-automaton.md) with $n$ accepting pairs accepts some infinite tree, that is, whether its [language](infinite-tree-automata-model/rabin-tree-automata/language.md) is nonempty, can be decided in deterministic time $(mn)^{O(n)}$, where $m$ is the size of its transition diagram: the number of its states plus the number of its transitions $(q, a, q', q'')$.

## Remarks

The source's claims beyond the statement above. Emerson and Jutla write after the proof of their Theorem 4.1: "Note that m is the size of the transition diagram, which for an automaton on binary trees can be cubic in the number of states, $m_0$, i.e., $m = O(m_0^3)$. As a function of the number of states, however, we still get the same order of growth, i.e., $(mn)^{O(n)} = (m_0^3 n)^{O(n)} = (m_0 n)^{3 \cdot O(n)} = (m_0 n)^{O(n)}$." W. Thomas states: "In [EJ88] (see also [Em96]) it is proved that the non-emptiness problem for Rabin tree automata with m states and n accepting pairs is solvable in time $O((mn)^{3n})$." (remarks after the proof of Theorem 6.18).

## Depends on

- [Rabin Tree Automaton](infinite-tree-automata-model/rabin-tree-automata/rabin-tree-automaton.md)
- [Language](infinite-tree-automata-model/rabin-tree-automata/language.md)

## Proof depends on

- [Nonemptiness of a Rabin tree automaton as a finite Rabin game](nonemptiness-of-a-rabin-tree-automaton-as-a-rabin-game.md)

## Sources

- E. A. Emerson and C. S. Jutla, "The complexity of tree automata and logics of programs", *SIAM Journal on Computing* 29(1) (1999) 132–158, <https://doi.org/10.1137/S0097539793304741> (journal version of the paper in *Proceedings of the 29th IEEE FOCS*, 1988): Observation 3.1 (reduction to a one-letter alphabet), Theorem 4.1, its proof (for a transition diagram of size $m$) and the remark after it.
- W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997; numbering of the preprint): the remarks after the proof of Theorem 6.18.
