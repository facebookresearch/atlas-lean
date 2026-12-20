# A single terminal accepting configuration for a tree walker

Consider a deterministic tree-walking automaton on finite ordered full binary trees with labels in a finite alphabet. Use the root-acceptance convention: a run accepts if it starts in the initial state at the root and reaches the root in a final state. A transition may move the head to a neighbor or leave it in place.

From any such automaton one can construct a deterministic walker accepting exactly the same trees with a single final state $q_f$. On each input tree, $(q_f,\varepsilon)$, where $\varepsilon$ denotes the root, is its unique final configuration and has no outgoing transition. This assertion concerns the final configuration; it does not require every run to terminate.

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)

## Proof depends on

None.

## Sources

- A. Muscholl, M. Samuelides and L. Segoufin, [“Complementing deterministic tree-walking automata”](https://www.di.ens.fr/~segoufin/Papers/Mypapers/complement-TA.pdf), *Information Processing Letters* 99 (2006), 33–39, §2, Definition 1 and Lemma 1 of the authors' text.
