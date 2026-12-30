# Equal-volume boxes with distinct surface areas

**Higher-dimensional question (TOPP 78).** Fix an integer $d\ge 3$. Can some box in $\mathbb{R}^d$ be tiled by a finite family of at least two boxes of equal volume with pairwise distinct surface areas? As in the plane, consider [real edge lengths](real-side-lengths.md) and the restriction to [rational tile edge lengths](rational-side-lengths.md) separately.

TOPP leaves the higher-dimensional analogy implicit. Here a box is a rigid image of $\prod_{i=1}^d[0,a_i]$ with $a_i>0$. The tiles must have pairwise disjoint interiors and their union must equal the outer box. For a tile with edge lengths $a_1,\ldots,a_d$, use volume $V$ and total boundary area $S$ in place of area and perimeter:

$$
V=\prod_{i=1}^d a_i, \qquad
S=2\sum_{i=1}^d \prod_{\substack{1\le j\le d\\j\ne i}} a_j.
$$

## Depends on

- [Rigid motions](../../../part-01/platonic-solids-and-regular-polytopes/isom.md): the outer box and each tile may have their own position and orientation.

## Proof depends on

The question does not assume an answer.

## Expansion

Specify the tiling relation for closed boxes in each dimension. The surface area is that of each whole tile, including the parts of its boundary shared with other tiles.

## Sources

- Erik D. Demaine, Joseph S. B. Mitchell and Joseph O’Rourke (eds.), *The Open Problems Project*, problem 78, *Rectangling a Rectangle* (25 March 2012), Statement, Conjecture and Further questions.
