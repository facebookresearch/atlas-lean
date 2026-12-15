# Labelled supergrids are uniformly interpretable in Cartesian frames of sets extending linearly in 2D

Let $T \subseteq \mathbb R^n$ [extend linearly in 2D](affine-betweenness-structures.md), with betweenness relation $\beta$. There is a computable function $I$ such that, for each nonempty finite set $S$ of tile symbols, there is a class $\mathcal G(T, S)$ of $S$-labelled supergrids containing every $S$-labelled grid, and $I$ is a uniform interpretation of $\mathcal G(T, S)$ in the class $\mathcal C(T, S)$ of $S$-labelled Cartesian frames $(T, \beta, P, p_0, p_x, p_y)$ with domain $T$.

## Depends on

- [Affine betweenness structures](affine-betweenness-structures.md)

## Proof depends on

None.

## Expansion

- Define tile types, the [Wang tiles](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) with colours in $\mathbb N$ (Kuusisto, Meyers and Virtema, Section 2.4).
- Define tile symbols, the unary relation symbols $P_t$ of tile types $t$ (Kuusisto, Meyers and Virtema, Section 2.4).
- Define the grid $(\mathbb N^2, H, V)$ with its horizontal and vertical successor relations (Kuusisto, Meyers and Virtema, Section 2.2).
- Define supergrids, the $\{H, V\}$-structures that contain the grid as a substructure (Kuusisto, Meyers and Virtema, Section 2.2).
- Define $S$-labelled grids (Kuusisto, Meyers and Virtema, Section 4.2).
- Define $S$-labelled supergrids (Kuusisto, Meyers and Virtema, Section 4.2).
- Define uniform interpretations of a class of structures in another (Kuusisto, Meyers and Virtema, Section 2.1).
- Define sequences in $T$, the nonempty subsets of a line in $T$ (Kuusisto, Meyers and Virtema, Section 4).
- Define discretely spaced sequences in $T$ (Kuusisto, Meyers and Virtema, Definition 4.1).
- Define discretely infinite sequences in $T$ (Kuusisto, Meyers and Virtema, Definition 4.2).
- Define the zero-points of a sequence in $T$ and sequences with a zero (Kuusisto, Meyers and Virtema, Definition 4.3).
- Define ω-like sequences in $T$ (Kuusisto, Meyers and Virtema, Definition 4.4).
- Define the successor relation $E$ of a sequence, on pairs of distinct adjacent points (Kuusisto, Meyers and Virtema, Definition 4.6).
- Define Cartesian frames with domain $T$ (Kuusisto, Meyers and Virtema, Definition 4.8).
- Define the intersection points of a Cartesian frame (Kuusisto, Meyers and Virtema, Definition 4.9).
- Define the diagonal successor of an intersection point (Kuusisto, Meyers and Virtema, Definition 4.10).
- Define $S$-labelled Cartesian frames (Kuusisto, Meyers and Virtema, Definition 4.11).
- Define the interpretation $I$ by the first-order formulas $\varphi_{\mathrm{Dom}}$, $\varphi_H$, $\varphi_V$ and $\varphi_{P_t}$ over $\{\beta, P, p_0, p_x, p_y\}$ (Kuusisto, Meyers and Virtema, proof of Lemma 4.13).
- Prove that an ω-like sequence in $T$ with successor relation $E$ admits an embedding of $(\mathbb N, \mathrm{succ})$ that sends $0$ to its zero-point (Kuusisto, Meyers and Virtema, Lemma 4.7).
- Prove that in every $S$-labelled Cartesian frame $C$ with domain $T$ there is an embedding of an $S$-labelled grid into the structure that $I$ defines in $C$ (stated without proof in Kuusisto, Meyers and Virtema, proof of Lemma 4.13).
- Prove that for every $C \in \mathcal C(T, S)$ the structure that $I$ defines in $C$ is isomorphic to an $S$-labelled supergrid $G_C$ (stated without proof in Kuusisto, Meyers and Virtema, proof of Lemma 4.13).
- Prove that, since $T$ extends linearly in 2D, for every $S$-labelled grid $A$ there is $C \in \mathcal C(T, S)$ with $G_C \cong A$ (stated without proof in Kuusisto, Meyers and Virtema, proof of Lemma 4.13).

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, "Undecidable First-Order Theories of Affine Geometries", *Logical Methods in Computer Science* 9(4), 2013, paper 26, doi:10.2168/LMCS-9(4:26)2013; read as arXiv:1310.8200v3, <https://arxiv.org/abs/1310.8200v3>: Sections 2.1, 2.2, 2.4 and 4.2, Definitions 4.1 to 4.4, 4.6 and 4.8 to 4.11, Lemma 4.7, Lemma 4.13 and its proof.
