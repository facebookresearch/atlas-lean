# Equal-volume boxes with distinct surface areas

**Higher-dimensional question (TOPP 78).** Fix an integer $d\ge 3$. Can some box in $\mathbb{R}^d$ be tiled by a finite family of at least two boxes of equal volume with pairwise distinct surface areas? As in the plane, consider [real edge lengths](real-side-lengths.md) and the restriction to [rational tile edge lengths](rational-side-lengths.md) separately.

TOPP leaves the higher-dimensional analogy implicit. Here a box is a rigid image of $\prod_{i=1}^d[0,a_i]$ with $a_i>0$. The tiles must have pairwise disjoint interiors and their union must equal the outer box. For a tile with edge lengths $a_1,\ldots,a_d$, use volume $V$ and total boundary area $S$ in place of area and perimeter:

$$
V=\prod_{i=1}^d a_i, \qquad
S=2\sum_{i=1}^d \prod_{\substack{1\le j\le d\\j\ne i}} a_j.
$$

Precisely, a finite family of boxes $T_1,\dots,T_n$ in $\mathbb R^d$ *tiles* a box $Q\subset\mathbb R^d$ if $Q=T_1\cup\dots\cup T_n$ and the interiors of $T_i$ and $T_j$ are disjoint whenever $i\ne j$. Boxes are closed, so tiles may meet along their boundaries. The surface area $S$ is that of the whole tile. A part of its boundary that a tile shares with another one counts in full for both.

For the fixed $d$, the question asks whether some box $Q$ is tiled by $n\ge2$ boxes with the same value of $V$ and pairwise distinct values of $S$. It is asked once with arbitrary positive real edge lengths, and once for tiles whose edge lengths are all rational.

## Depends on

- [Rigid motions](../../../part-01/platonic-solids-and-regular-polytopes/isom.md): the outer box and each tile may have their own position and orientation.

## Proof depends on

The question does not assume an answer.

## Sources

- Erik D. Demaine, Joseph S. B. Mitchell and Joseph O’Rourke (eds.), *The Open Problems Project*, problem 78, *Rectangling a Rectangle* (25 March 2012), Statement, Conjecture and Further questions.
