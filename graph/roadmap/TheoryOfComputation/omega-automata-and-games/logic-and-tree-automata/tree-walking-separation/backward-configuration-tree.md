# The backward configuration tree of a deterministic walker

Let $A$ be a deterministic tree-walking automaton with root acceptance on finite ordered full binary trees. Suppose its unique final configuration consists of the final state $q_f$ at the root $\varepsilon$ and has no outgoing transition. Fix an input tree $t$. A configuration is a pair consisting of a state of $A$ and a node of $t$.

Form the graph whose vertices are **only** the configurations from which $A$ can reach $(q_f,\varepsilon)$ on $t$, including that configuration itself. Draw an edge $x\to y$ exactly when a single forward step of $A$ on $t$ goes from $y$ to $x$. This graph is a finite tree rooted at $(q_f,\varepsilon)$, with edges directed away from the root.

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)

## Proof depends on

None.

## Sources

- A. Muscholl, M. Samuelides and L. Segoufin, [“Complementing deterministic tree-walking automata”](https://www.di.ens.fr/~segoufin/Papers/Mypapers/complement-TA.pdf), *Information Processing Letters* 99 (2006), 33–39, §2, the convention following Lemma 1, Definition 2 and Lemma 2 (credited there to Sipser).
