# Stability of a single superflat graph

Let $G$ be a simple undirected graph, finite or infinite. Suppose that for each
integer $r\ge 0$ there is an integer $m\ge 1$ such that $G$ contains no exact
$r$-subdivision of the complete graph on $m$ vertices as a subgraph, induced or
otherwise. Each edge is replaced by a path of $r+1$ edges with new internal
vertices distinct across paths.

Then $G$ is stable: for each first-order formula $\varphi(\bar x;\bar y)$ in
equality and adjacency there is a positive integer $N$ for which there are no
vertex tuples $\bar a_1,\ldots,\bar a_N$ and $\bar b_1,\ldots,\bar b_N$ in $G$,
of the lengths of $\bar x$ and $\bar y$ respectively, satisfying

$$
G\models\varphi(\bar a_i;\bar b_j)\quad\Longleftrightarrow\quad i<j
\qquad (1\le i,j\le N).
$$

The bound may depend on $G$ and on the formula. The two variable blocks may
have different lengths.

## Depends on

- [Superflat graph classes](superflat-classes.md)
- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Superflatness via flatness of elementarily equivalent graphs](flatness-under-elementary-equivalence.md)
- [A flat graph admits no definable infinite ordering](no-definable-infinite-order-in-a-flat-graph.md)
- [Compactness theorem for first-order logic](../../../../Logic/model-theory/compactness-theorem-for-first-order-logic.md)

## Sources

- K.-P. Podewski and M. Ziegler, [*Stable graphs*](https://doi.org/10.4064/fm-100-2-101-107), Fundamenta Mathematicae 100 (1978), 101–107, Definition 5, p. 105, and Corollary 10, p. 107.
- H. Adler and I. Adler, [*Interpreting nowhere dense graph classes as a classical notion of model theory*](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), European Journal of Combinatorics 36 (2014), 322–330, §§2–3, definition before Remark 2 and Fact 4, pp. 4–6 of the accepted manuscript.
