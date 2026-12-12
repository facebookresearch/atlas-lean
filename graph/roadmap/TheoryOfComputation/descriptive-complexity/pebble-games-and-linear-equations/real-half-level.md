# The real intermediate level characterizes counting equivalence

For each $k\ge2$ and every pair of finite nonempty simple graphs $G,H$, the system $\mathrm{ISO}(k-\tfrac12)$ has a nonnegative real solution if and only if $G\equiv_C^k H$. Thus the level with continuity through $k$ and adjacency compatibility only through $k-1$ corresponds to the ordinary **bijective** $k$-pebble game.

## Proof sketch

From $C^k$-equivalence, assign weights using counts of tuple types. Conversely, when $k=2$, the singleton weights form a doubly stochastic matrix $X$ with $AX=XB$, where $A,B$ are the two adjacency matrices. This is fractional isomorphism, so Theorem 4.3 gives $C^2$-equivalence. When $k\ge3$, level-two adjacency compatibility is present and Lemma 5.3 gives local-isomorphism support. In the good tuple solution of Corollary 5.8, the matching classes for a coordinate replacement have the same size; Duplicator uses them to choose a bijection.

## Depends on

- [Integer and intermediate real levels of graph isomorphism](real-isomorphism-levels.md)
- [Equivalence in finite-variable logic with or without counting](finite-variable-equivalence.md)
- [The bijective pebble game](bijective-pebble-game.md)

## Proof depends on

- [Weights from counting types solve the intermediate system](proof-components/type-weights.md)
- [Level-two compatibility forces local-isomorphism support](proof-components/positive-support.md)
- [Good solutions in tuple coordinates](proof-components/good-tuple-solutions.md)
- [The bijective pebble game characterizes counting logic](counting-game-characterization.md)
- [Fractional isomorphism and two-variable counting logic](fractional-isomorphism.md)

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §1, pp. 2–3; §4.1, Theorem 4.3; §§5.1.1–5.1.2, Lemmas 5.1 and 5.3, Corollary 5.8 and Theorem 5.9.
