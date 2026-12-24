# The fresh-name expansion satisfies the global translation TBox

Fix a finite negation-normal-form concept $C$, a rigid role name $r$, and the corresponding fresh names $X_D$ and TBox $\mathcal T_C$ of the temporal translation, for either temporal operator pair. Let $\mathcal I$ be a temporal interpretation satisfying $C$ at the root and having a transitive relation for $r$. At every time node $w$, assign each $X_D$ the extension of $\forall r.D$ in $\mathcal I$ at $w$, leaving the tree, domain, role relations, and all other concept-name assignments unchanged. The resulting interpretation satisfies every inclusion of $\mathcal T_C$ at every time node.

## Depends on

- [The temporal translation and TBox for a transitive rigid role](ctl-alc-transitivity-translation.md)
- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [Temporal interpretations for branching-time ALC](ctl-dl-interpretation.md)
- [Concept extensions in a branching-time interpretation](ctl-dl-concept-extension.md)
- [TBox semantics for branching-time description logics](ctl-dl-tbox.md)

## Proof depends on

- [Interpreting fresh names by role restrictions preserves concept extensions](ctl-alc-transitivity-forward-preservation.md)

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” KR 2014, AAAI Press, author PDF https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf, §3, proof of Theorem 2, PDF pp. 3–4, forward direction and verification of the global TBox.
