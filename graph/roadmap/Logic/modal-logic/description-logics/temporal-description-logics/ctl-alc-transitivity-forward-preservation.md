# Interpreting fresh names by role restrictions preserves concept extensions

Fix a finite negation-normal-form concept $C$, a rigid role name $r$, and its translation data $\mathrm{cl}(C)$, $X_D$, and $E^{\mathrm{tr}}$ as in the temporal translation, for either the strict or the non-strict temporal operator pair. Let $\mathcal I$ be a temporal interpretation satisfying $C$ at the root and having a transitive relation for $r$. Write $E^{\mathcal I,w}$ for the extension of $E$ at time node $w$. Form $\widehat{\mathcal I}$ by assigning each fresh $X_D$ the set $(\forall r.D)^{\mathcal I,w}$ at each $w$, keeping the time tree, domain, role relations, and all other concept-name assignments unchanged. Then for every $E\in\mathrm{cl}(C)$ and every time node $w$,

$$
(E^{\mathrm{tr}})^{\widehat{\mathcal I},w}=E^{\mathcal I,w}.
$$

## Depends on

- [The temporal translation and TBox for a transitive rigid role](ctl-alc-transitivity-translation.md)
- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [Temporal interpretations for branching-time ALC](ctl-dl-interpretation.md)
- [Concept extensions in a branching-time interpretation](ctl-dl-concept-extension.md)
- [TBox semantics for branching-time description logics](ctl-dl-tbox.md)

## Proof depends on

None.

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” KR 2014, AAAI Press, author PDF https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf, §3, proof of Theorem 2, PDF pp. 3–4, forward direction.
