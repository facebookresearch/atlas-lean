# A recurrent shape after restricting a subshift

For every nonempty edge-to-edge rhombus subshift $X$ on a finite shapeset $S$, there are a subset $S'\subseteq S$ and a shape $r\in S'$ such that $\rho_{S'}(X)$ is nonempty and $r$ is uniformly recurrent in **every** tiling in $\rho_{S'}(X)$.

## Depends on

- [Uniform recurrence of a rhombus shape](uniform-recurrence-of-a-rhombus-shape.md)
- [Restriction to a rhombus shapeset](restriction-to-a-rhombus-shapeset.md)

## Proof depends on

- [A rhombus shape is recurrent or avoidable](recurrent-or-avoidable-rhombus.md)

## Expansion

Induct on the number of shapes. For a single shape the conclusion holds without restricting. Otherwise pick one shape: if it is not uniformly recurrent in every tiling, Lemma 24 permits its removal while keeping a nonempty restriction, to which the induction hypothesis applies.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; §3.3, Lemma 25 and its proof of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
