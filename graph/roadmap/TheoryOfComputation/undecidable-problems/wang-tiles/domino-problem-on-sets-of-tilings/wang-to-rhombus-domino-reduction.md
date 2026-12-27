# A many-one reduction from Wang tiling to rhombus domino problems

Fix a finite rhombus shapeset $\mathcal S$ and a nonempty subshift $X$ of edge-to-edge tilings by translates of its shapes. Write $D_{\square}(W)=1$ if the nonempty finite Wang tileset $W$ tiles the square grid $\mathbb Z^2$ by translation, with identical colors on shared edges. The input and output tilesets use natural-number color labels and contain at least one tile of every shape in their respective shapesets.

There are a nonempty subset $\mathcal U\subseteq\mathcal S$ and a shape $r\in\mathcal U$ for which the following map $\Phi$ is a total computable many-one reduction. Fix a labeling of the sides of $r$ by an affine image of the unit square. For every input $W$, the rhombus tileset $\Phi(W)$ consists of the following tiles:

- On $r$, one copy of each square tile in $W$, with colors placed on the corresponding sides.
- On each shape in $\mathcal U\setminus\{r\}$ having exactly one edge type in common with $r$, one tile for each color used in $W$. It has that color on both edges of the shared type and a fresh blank color on the other two edges. Edge vectors are compared up to sign.
- On each shape in $\mathcal U$ with no edge type in common with $r$, one tile with the blank color on every edge.
- On each shape in $\mathcal S\setminus\mathcal U$, one tile with a distinct fresh color on each edge. These colors are distinct across all edges of all these tiles and different from the blank color and the colors of $W$.

The parameters $\mathcal U$ and $r$ are fixed for $X$, not supplied as inputs to the map. For every $W$,

$$
D_{\square}(W)=1 \quad\Longleftrightarrow\quad \mathrm{Domino}(X)(\Phi(W))=1.
$$

## Depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)
- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)

## Proof depends on

- [A recurrent rhombus grid in a shape restriction](recurrent-rhombus-grid-in-a-shape-restriction.md)

## Sources

- Benjamin Hellouin de Menibus, Victor H. Lutfalla and Camille Noûs, "The Domino problem is undecidable on every rhombus subshift", [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1), Section 2.3, Definition 10; Section 3.2, Proposition 22 and Figures 20–21; Section 3.3, Theorem 26, Figure 23 and Remark 27.
