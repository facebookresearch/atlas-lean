# Muller tree automata convert to parity tree automata

For every [Muller tree automaton](infinite-tree-automata-model/muller-tree-automata/muller-tree-automaton.md) one can construct a
[parity tree automaton](infinite-tree-automata-model/parity-tree-automata/parity-tree-automaton.md) accepting the same infinite trees;
conversely, every parity tree automaton has a Muller tree automaton accepting the same trees. The construction runs the given Muller
automaton and keeps, in its state, the order of the latest visits to the states of that automaton together with the position of the
last change (an order vector with hit); the hit position, together with whether the set of states listed from it onwards belongs to
the Muller accepting family $\mathcal{F}$, provides the parity index.

## Depends on

- [Muller accepted language](infinite-tree-automata-model/muller-tree-automata/language.md)
- [Parity accepted language](infinite-tree-automata-model/parity-tree-automata/language.md)

## Sources

- W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997; numbering of the preprint): Theorem 6.5, Remark 6.6 and the proof of Theorem 6.5, and the remark before it on converting parity tree automata into Muller tree automata.
