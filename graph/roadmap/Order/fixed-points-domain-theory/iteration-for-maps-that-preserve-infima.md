# Greatest fixed points by iteration for maps that preserve infima

Let $L$ be a [complete lattice](../lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md) and let $E:L\to L$ satisfy $E\bigl(\bigwedge_jx_j\bigr)=\bigwedge_jE(x_j)$ for every nonempty family $(x_j)$ in $L$. Let $p\in L$, and write $E^0(p)=p$ and $E^{k+1}(p)=E(E^k(p))$. Put

$$
g=\bigwedge_{k\ge1}E^k(p),\qquad h=\bigwedge_{k\ge0}E^k(p)=p\wedge g .
$$

1. $g$ is the greatest fixed point of the map $x\mapsto E(p\wedge x)$. More precisely $E(p\wedge g)=g$, and every $x\in L$ with $x\le E(p\wedge x)$ satisfies $x\le g$.
2. $h$ is the greatest fixed point of the map $x\mapsto p\wedge E(x)$. More precisely $p\wedge E(h)=h$, and every $x\in L$ with $x\le p\wedge E(x)$ satisfies $x\le h$.
3. $g=E(h)$.

So for these two maps the displayed infima of the natural-number iterates $E^k(p)$ give the greatest fixed points; the iterates themselves need not be decreasing or become constant. No chain condition on $L$ is needed.

## Depends on

- [Complete lattice](../lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)
- [Greatest fixed point of a monotone map](knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

- [The greatest fixed point of a monotone map on a complete lattice](knaster-tarski-fixed-point-theorem/is-greatest-gfp.md), only for the name: the elements $g$ and $h$ are the ones of that page for the two maps

## Expansion

Look for the statement in a textbook on order theory or on the semantics of modal fixed points and cite it with an exact locator.

## Sources

- J. Y. Halpern and Y. Moses, *Knowledge and common knowledge in a distributed environment*, Journal of the ACM 37(3) (1990), 549–587, Appendix A (not read; unverified): background, for greatest fixed points of operators on events.
- The statement for complete lattices and its proof are derived here.
