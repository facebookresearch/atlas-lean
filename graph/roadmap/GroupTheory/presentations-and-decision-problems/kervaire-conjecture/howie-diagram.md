# Howie diagram over a relative presentation

**Definition (Klyachko, §5, arXiv p. 3 (maps, pre-edges, corners), and §6, arXiv pp. 6–7).** Let $H$ be a group, let $T$ be a set of generator symbols disjoint from $H$, and let $R$ be a family of relator words in $H*F(T)$, where $F(T)$ is the free group on $T$. The relative presentation $\langle H,T\mid R=1\rangle$ denotes $(H*F(T))/\langle\!\langle R\rangle\!\rangle$, where the double brackets denote normal closure in the free product.

A map $M$ on a closed oriented surface is given by a finite family of continuous maps from compact oriented disks, called faces. A nonempty finite set of corners on each disk boundary partitions it into intervals called pre-edges. Vertices and edges are the images of corners and pre-edges, respectively. Each face interior maps homeomorphically onto its image and preserves orientation, and each pre-edge interior maps homeomorphically onto the edge interior; the endpoints of a pre-edge may map to the same vertex, including for a one-corner disk. Distinct edges have disjoint interiors, distinct face interiors have disjoint images, and the disk images cover the surface.

Orient each edge and give it a label in $T$; give each corner a label in $H$. Write $\lambda$ for these labels. The label of a vertex is the clockwise product of the labels of all corners that map to it, defined up to conjugacy in $H$. For a face, enumerate its pre-edges $e_1,\ldots,e_k$ counterclockwise, with $c_j$ the corner immediately after $e_j$. Set $\varepsilon_j=1$ if this traversal follows the orientation of $M(e_j)$ and $\varepsilon_j=-1$ otherwise. The face reading starting at $e_1$ is

$$
\prod_{j=1}^k \lambda(M(e_j))^{\varepsilon_j}\lambda(c_j).
$$

Changing the starting pre-edge cyclically permutes the reading. Designate some vertices and faces as exterior and call the rest interior. The labeled map is a Howie diagram over the presentation if every interior vertex has identity label and every interior face reads a cyclic permutation of a relator in $R$ or its inverse.

For two distinct interior faces sharing an edge labeled $t$, start each counterclockwise reading at its pre-edge over the shared edge. The readings have the form $t^\varepsilon W_1$ and $t^{-\varepsilon}W_2$, where $W_1$ and $W_2$ are the remaining boundary labels. The pair is reducible across that edge if $W_1W_2=1$ in $H*F(T)$. Equivalently, the readings are inverse when the shared edge comes first in one reading and last in the other: $t^\varepsilon W_1$ and $W_2t^{-\varepsilon}$. A diagram is reduced if it has no such pair.

## Sources

- A. A. Klyachko, *The Kervaire–Laudenbach conjecture and presentations of simple groups*, Algebra Logic 44 (2005), 219–242, <https://doi.org/10.1007/s10469-005-0023-y>. See [arXiv:math/0409146](https://arxiv.org/abs/math/0409146), §5, p. 3 (maps, pre-edges, corners), and §6, pp. 6–7 (vertex and face labels, relative presentation $(*)$, and the definitions of Howie diagrams and reducedness).
