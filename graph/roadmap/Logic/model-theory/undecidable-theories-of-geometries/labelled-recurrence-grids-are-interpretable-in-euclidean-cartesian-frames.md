# Labelled recurrence grids are uniformly interpretable in Euclidean Cartesian frames

Let $n \ge 2$. There is a computable function $K$ such that, for each nonempty finite set $S$ of tile symbols, $K$ is a uniform interpretation of the class of $S$-labelled recurrence grids in the class of $S$-labelled Cartesian frames with domain $\mathbb R^n$, where frames are expansions $(\mathbb R^n, \beta, P, p_0, p_x, p_y)$ of the [betweenness structure](affine-betweenness-structures.md) of $\mathbb R^n$.

## Depends on

- [Affine betweenness structures](affine-betweenness-structures.md)

## Proof depends on

- [ω-like sequences in Euclidean space are copies of the naturals](omega-like-sequences-in-euclidean-space-are-copies-of-the-naturals.md)

## Expansion

- Define uniform interpretations of a class of structures in another (Kuusisto, Meyers and Virtema, Section 2.1).
- Define Cartesian frames with domain $T$ (Kuusisto, Meyers and Virtema, Definition 4.8).
- Define $S$-labelled Cartesian frames (Kuusisto, Meyers and Virtema, Definition 4.11).
- Define tile types (Kuusisto, Meyers and Virtema, Section 2.4).
- Define tile symbols, the unary relation symbols $P_t$ of tile types $t$ (Kuusisto, Meyers and Virtema, Section 2.4).
- Define recurrence grids (Kuusisto, Meyers and Virtema, Section 2.2).
- Define $S$-labelled recurrence grids (used without definition in Kuusisto, Meyers and Virtema, after Lemma 4.12).
- Define the interpretation $I$ of $S$-labelled supergrids in $S$-labelled Cartesian frames, given by the first-order formulas $\varphi_{\mathrm{Dom}}$, $\varphi_H$, $\varphi_V$ and $\varphi_{P_t}$ (Kuusisto, Meyers and Virtema, proof of Lemma 4.13).
- Prove that in an $S$-labelled Cartesian frame with domain $\mathbb R^n$, the structure that $I$ defines is isomorphic to an $S$-labelled expansion of the grid $\mathbb N \times \mathbb N$ (stated without proof in Kuusisto, Meyers and Virtema, proof of Lemma 4.14).
- Prove that the recurrence relation of that grid is defined in the frame by a first-order formula that does not depend on $S$ (not covered in Kuusisto, Meyers and Virtema).
- Prove that every $S$-labelled recurrence grid is isomorphic to the structure that $I$, extended by the recurrence relation, defines in some $S$-labelled Cartesian frame with domain $\mathbb R^n$ (stated without proof in Kuusisto, Meyers and Virtema, proof of Lemma 4.13).

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, "Undecidable First-Order Theories of Affine Geometries", *Logical Methods in Computer Science* 9(4), 2013, paper 26, doi:10.2168/LMCS-9(4:26)2013; read as arXiv:1310.8200v3, <https://arxiv.org/abs/1310.8200v3>: Sections 2.1, 2.2 and 2.4, Definitions 4.8 and 4.11, the proof of Lemma 4.13 and Lemma 4.14.
