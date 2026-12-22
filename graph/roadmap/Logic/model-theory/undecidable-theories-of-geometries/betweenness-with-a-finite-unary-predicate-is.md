# Betweenness with a finite unary predicate has a Π⁰₁-hard theory

If T extends linearly in 2D, the first-order theory of the structures (T, β, P) with P a finite subset of T is Π⁰₁-hard, hence undecidable.

**Theorem (Kuusisto, Meyers and Virtema).** Let $T \subseteq \mathbb R^n$ and let $\beta$ be the corresponding betweenness relation. If $T$ [extends linearly in 2D](affine-betweenness-structures.md), then the first-order theory of the class $\mathcal F(T, \beta) = \{(T, \beta, P) \mid P \subseteq T \text{ finite}\}$ is $\Pi^0_1$-hard.

The source notes that the argument adapts to other restricted expansion classes, with $P$ ranging over polygons, finite unions of closed rectangles or semialgebraic sets.

## Depends on

- [Affine betweenness structures](affine-betweenness-structures.md)
- [The arithmetical class $\Pi_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Finite Cartesian frame](finite-cartesian-frame.md)
- [Intersection point of a finite Cartesian frame](finite-frame-intersection-point.md)
- [Diagonal successor in a finite Cartesian frame](finite-frame-diagonal-successor.md)
- [A first-order sentence for tile matching](tile-matching-first-order-sentence.md)

## Expansion

The frame, intersection-point, and diagonal-successor definitions give the geometric setup for Lemmas 5.5 and 5.6. The tile-matching sentence handles the local color constraints in Theorem 5.7. The remaining steps are:

- Establish Gurevich and Koryakov's $\Sigma^0_1$-completeness result for periodic tiling, and hence $\Pi^0_1$-completeness of its complement. An instance asks whether a finite nonempty tile set tiles a grid of positive width and height with horizontal and vertical successors taken modulo the respective dimensions. Theorem 2.4 cites the completeness result without proof.
- Give a precise finite-frame labelling and establish its effective first-order definability relative to finite-predicate expansions with three named points (Lemma 5.5). Definition 5.4 uses the claimed positive-integer tile rank from Section 2.4, but ordinary lexicographic order on $\mathbb N^4$ gives some tiles infinitely many predecessors.
- Establish the uniform first-order interpretation of labelled tori in labelled finite frames, including both wraparound relations and realization of every labelling in every positive size (Lemma 5.6). As printed, the wraparound tests use the untrimmed intersection domain, so an intersection point excluded from the torus domain can still block a wraparound edge.
- Combine the frame sentence with the translated tile-matching sentence and existentially quantify the three named points. Establish that the resulting sentence has a model with $P$ finite exactly when some torus is tilable, so its negation belongs to the common theory exactly when no torus is tilable (Theorem 5.7).

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, "Undecidable First-Order Theories of Affine Geometries", *Logical Methods in Computer Science* 9(4), 2013, paper 26, pp. 1–23, <https://doi.org/10.2168/LMCS-9(4:26)2013>; numbers from arXiv:1310.8200v3, <https://arxiv.org/abs/1310.8200v3>: Section 5: Lemmas 5.5 and 5.6, Theorem 5.7; Theorem 2.4 (periodic tiling).
- Y. Gurevich and I. O. Koryakov, "Remarks on Berger's paper on the domino problem", *Siberian Mathematical Journal* 13(2):319–321, 1972, <https://doi.org/10.1007/BF00971620>: the periodic tiling problem, as recalled in Section 2.4 (Theorem 2.4) of the version of the first source read.
