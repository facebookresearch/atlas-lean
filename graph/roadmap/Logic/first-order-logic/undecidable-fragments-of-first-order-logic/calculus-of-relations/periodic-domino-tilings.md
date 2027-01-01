# Periodic domino tilings of the integer plane

Let $\mathcal D=(D,H,V)$ be a [domino system](../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md), with finite set of pieces $D$ and horizontal and vertical adjacency relations $H$ and $V$. A tiling of the integer plane is a map $\tau:\mathbb Z^2\to D$ satisfying, for every $x,y\in\mathbb Z$,

$$
(\tau(x,y),\tau(x+1,y))\in H,\qquad
(\tau(x,y),\tau(x,y+1))\in V.
$$

It is **periodic** if there are positive integers $h,v$ such that for all $x,y\in\mathbb Z$,

$$
\tau(x+h,y)=\tau(x,y)=\tau(x,y+v).
$$

The periodic domino problem asks whether a given $\mathcal D$ admits such a periodic tiling. The periods are not part of the input.

## Depends on

- [Domino systems on square tori](../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)

## Proof depends on

None.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, [authors’ copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), Definitions 3.1.2 and 3.1.5 (pp. 89–90) and Appendix A.5 (p. 419).
