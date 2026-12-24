# Closing the rigid role recovers the translated concept extensions

Fix a finite negation-normal-form concept $C$, a rigid role name $r$, and its temporal translation $(C^{\mathrm{tr}},\mathcal T_C)$, for either the strict or the non-strict temporal operator pair. Let $\mathcal J$ satisfy $C^{\mathrm{tr}}$ at the root and $\mathcal T_C$ globally. Write $R\subseteq\Delta\times\Delta$ for the relation interpreting $r$ at every time node, where $\Delta$ is the common domain. Form $\mathcal J^+$ by replacing only $R$ by $R^+$ at every node. Here $(a,b)\in R^+$ means that for some integer $k\geq 1$ there are $a_0,\ldots,a_k\in\Delta$ with $a_0=a$, $a_k=b$, and $(a_i,a_{i+1})\in R$ for all $0\leq i<k$. Writing $E^{\mathcal K,w}$ for the extension of $E$ in interpretation $\mathcal K$ at time node $w$, for every $E\in\mathrm{cl}(C)$ and every time node $w$ one has

$$
(E^{\mathrm{tr}})^{\mathcal J,w}=E^{\mathcal J^+,w}.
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

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” KR 2014, AAAI Press, author PDF https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf, §3, proof of Theorem 2, PDF pp. 3–4, reverse direction.
