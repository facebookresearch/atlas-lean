# Büchi tree automata are weaker than Muller tree automata

The set $T_2$ of infinite binary trees over $\{a, b\}$ in which every path carries only finitely many $b$ is accepted by a deterministic
[Muller tree automaton](infinite-tree-automata-model/muller-tree-automata/muller-tree-automaton.md) but by no
[Büchi tree automaton](infinite-tree-automata-model/buchi-tree-automata/buchi-tree-automaton.md), while its complement, the trees with
some path carrying infinitely many $b$, is accepted by a Büchi tree automaton (Rabin). Hence Büchi tree automata recognize strictly
fewer tree languages than Muller tree automata, and their tree languages are not closed under complementation.

## Depends on

- [Muller tree automata](infinite-tree-automata-model/muller-tree-automata/muller-tree-automaton.md)
- [Muller accepted language](infinite-tree-automata-model/muller-tree-automata/language.md)
- [Büchi tree automata](infinite-tree-automata-model/buchi-tree-automata/buchi-tree-automaton.md)
- [Büchi accepted language](infinite-tree-automata-model/buchi-tree-automata/language.md)

## Sources

- W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997; numbering of the preprint): Examples 6.2 and 6.3 with the argument for Example 6.3, credited to Rabin (1970).
