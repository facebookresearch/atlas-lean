# A grid map in the region reachable from a point with both successors

Let $F$ and $G$ be binary relations on a set $X$. For $R\in\{F,G\}$ call $b$ an $R$-successor of $a$ if $R(a,b)$. Suppose that:

- A point $p\in X$ has an $F$-successor and a $G$-successor.
- For each $R\in\{F,G\}$ and all $a,b\in X$, if $R(a,b)$ then $b$ has an $R$-successor.
- For all $a,b,c\in X$ with $F(a,b)$ and $G(a,c)$, some $d\in X$ satisfies both $G(b,d)$ and $F(c,d)$.

Let $Y$ consist of the points reachable from $p$ by finitely many forward steps along $F$ or $G$, allowing zero steps. There is a map $h:\mathbb N^2\to Y$ such that for every $i,j\in\mathbb N=\{0,1,\ldots\}$,

$$
F(h(i,j),h(i+1,j))\qquad\text{and}\qquad G(h(i,j),h(i,j+1)).
$$

Neither injectivity nor a prescribed value at $(0,0)$ is required.

## Depends on

None.

## Proof depends on

- [Grid tilings from square completion](grid-tilings-from-square-completion.md)

## Expansion

Closure of the set of points having both kinds of successor under all forward $F$- and $G$-steps.

## Sources

- The result is derived here. The grid convention is that of [the guarded grid sentence](three-guarded-variables-characterize-grids.md).
