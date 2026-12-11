# Deterministic tree-walking automata recognize regular tree languages

Let $L$ be the language recognized by a deterministic tree-walking automaton on finite ordered trees over a finite ranked alphabet. There is a finite bottom-up tree automaton recognizing $L$: on every tree its root state is accepting exactly when the walker accepts that tree.

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Bottom-up finite tree automata](../bottom-up-finite-tree-automata.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), §2 and the proof of Lemma 3.4, where the bottom-up automaton is used.
- M. Bojańczyk, [“Tree-walking automata”](https://www.mimuw.edu.pl/~bojan/upload/conflataBojanczyk08.pdf), LATA 2008, §2.1, Fact 1, for the simulation by subtree runs on binary trees.
