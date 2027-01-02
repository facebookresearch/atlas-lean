# Grohe–Mariño: fixed-point logic with counting captures PTIME on bounded tree-width

On every class of finite structures of bounded tree-width, inflationary fixed-point logic with counting captures polynomial time: it defines exactly the polynomial-time properties of such structures.

**Theorem (Grohe and Mariño, 1999).** Let $k \in \mathbb N$ and let $\mathcal C_k$ be the class of finite relational structures over a fixed vocabulary whose Gaifman graphs have tree-width at most $k$. A class $\mathcal Q \subseteq \mathcal C_k$ closed under isomorphism is decidable in polynomial time if and only if there is a sentence of inflationary fixed-point logic with counting $\mathrm{IFP{+}C}$ that defines $\mathcal Q$ within $\mathcal C_k$. In other words, $\mathrm{IFP{+}C}$ captures $\mathrm{PTIME}$ on structures of tree-width at most $k$. The page on [classes on which fixed-point logic with counting captures PTIME](../fixed-point-logic-with-counting-on-restricted-classes.md) lists this result together with those for trees, planar graphs and graphs without a $K_5$ minor.

## Expansion

A linear order on the universe of the input itself cannot be defined, since structures with nontrivial automorphisms (already the edgeless graph on two vertices) admit none that is isomorphism-invariant. Instead the proof uses the second, ordered number sort of $\mathrm{IFP{+}C}$: by induction along a definable family of tree decompositions of width at most $k$, one defines for each $(k+1)$-tuple the isomorphism type of the part of the structure below it, encoded numerically on the number sort; this yields an $\mathrm{IFP{+}C}$-interpretation of a canonical copy of the structure on an initial segment of the ordered numbers. The Immerman–Vardi theorem on ordered structures then captures $\mathrm{PTIME}$ on the canonical copy, and the definition is pulled back to the input structure.

Key unstated prerequisites needed before this node is ready for formalization:

- Fixed-point logic with counting and its ordered number sort
- Definable tree decompositions of bounded width and canonization on the number sort
- Pulling back definitions through interpretations

## Depends on

- [Tree-width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Proof depends on

- [Immerman-Vardi: FO + least fixed point is P on ordered structures](../immerman-vardi-theorem/immerman-vardi.md)

## Sources

- M. Grohe and J. Mariño, "Definability and descriptive complexity on databases of bounded tree-width", in *Database Theory (ICDT '99)*, Lecture Notes in Computer Science 1540, Springer (1999), 70–82, [doi:10.1007/3-540-49257-7_6](https://doi.org/10.1007/3-540-49257-7_6) (main theorem).
