# Tensor evaluation of open and closed binor diagrams

Let $D$ be a finite strand diagram in a horizontal strip, with $m$ free ends on the bottom boundary and $n$ free ends on the top boundary, where $m,n$ are nonnegative integers. There are no other boundary points of the strands, and crossings carry no over- or under-crossing data. Assume general position for the height coordinate: there are finitely many event heights, each containing just one event, namely a nondegenerate local minimum (cup), a nondegenerate local maximum (cap), or a transverse double crossing of two height-monotone branches. Between event heights all strand portions are strictly monotone in height. Order the strands from left to right at each regular height and order the free ends likewise on each boundary. Use $V=\mathbb C^2$ with basis $e_0,e_1$ and set

$$
T=\mathrm i\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad \mathrm i^2=-1.
$$

Assign the identity on $V$ to a through strand, the map $1\mapsto\sum_{u,v=0}^1T_{uv}e_u\otimes e_v$ to a cup, the map $e_u\otimes e_v\mapsto T_{uv}$ to a cap, and the map $e_u\otimes e_v\mapsto-e_v\otimes e_u$ to a crossing, where $u,v\in\{0,1\}$. Tensor the local maps in left-to-right order and compose them in bottom-to-top order. This defines a linear map $V^{\otimes m}\to V^{\otimes n}$, with $V^{\otimes 0}=\mathbb C$. A closed diagram defines a scalar, namely the image of $1$; the empty diagram has value $1$. Extend evaluation $\mathbb C$-linearly to formal linear combinations of diagrams with matching ordered boundaries. When composing or gluing diagrams along matching ends, expand linearly in each diagram separately before evaluating.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. A. Major, “A spin network primer,” American Journal of Physics 67 (1999), 972–980, doi:10.1119/1.19175, arXiv:gr-qc/9905020v2, §2.1, preprint pp. 3–4, including equations (3)–(4).
