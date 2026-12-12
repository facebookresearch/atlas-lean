# ∗-separated PRSPDL models

A [PRSPDL model](../propositional-dynamic-logic-with-parallel-compos/prspdl-specification.md) $\mathcal{M} = (S, \{R_a\}_a, \ast, V)$ is *$\ast$-separated* when, for all states $x, y, z, t \in S$, if $(x \ast y) \cap (z \ast t) \neq \emptyset$, then $x = z$ and $y = t$.

## Remarks

Balbiani and Tinchev state the condition for frames $\mathcal{F} = (W, R, \ast)$, on which models add a valuation: "$\ast$-separated frames, i.e. frames $\mathcal{F} = (W, R, \ast)$ such that for all $x, y, z, t \in W$, if $(x \ast y) \cap (z \ast t) \neq \emptyset$, then $x = z$ and $y = t$" (p. 19).

## Depends on

- [Semantic laws of PRSPDL](../propositional-dynamic-logic-with-parallel-compos/prspdl-specification.md)

## Sources

- P. Balbiani and T. Tinchev, "Definability and computability for PRSPDL", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic* 10, College Publications, 2014, pp. 16–33, [PDF](http://www.aiml.net/volumes/volume10/Balbiani-Tinchev.pdf): Section 2.2, p. 19 ($\ast$-separated frames), and Section 2.3, p. 19 (models on a frame).
