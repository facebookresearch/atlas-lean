# Rotations that carry one point to another form a line in space

To the rotation $g$ of the plane with centre $(x,y)$ and angle $\theta\in(0,2\pi)$, counterclockwise, assign the point $\rho(g)=(x,y,\cot(\theta/2))$ of $\mathbb R^3$. This is a bijection from the set of the orientation-preserving rigid motions that are not translations onto $\mathbb R^3$. Write $J(u,v)=(-v,u)$.

1. For $p,q\in\mathbb R^2$ the rotations $g$ with $g(p)=q$ correspond to the points of the line

    $$
    L_{pq}=\Bigl\{\Bigl(\frac{p+q}2+\frac t2\,J(q-p),\ t\Bigr):t\in\mathbb R\Bigr\}\subset\mathbb R^2\times\mathbb R ,
    $$

    and different pairs $(p,q)$ give different lines.
2. For fixed $p$ the lines $L_{pq}$, $q\in\mathbb R^2$, are pairwise skew, and every point of $\mathbb R^3$ lies on exactly one of them. The same holds for fixed $q$ and the lines $L_{pq}$, $p\in\mathbb R^2$.
3. Let $P\subset\mathbb R^2$ be a set of $n$ points and $\mathfrak L=\{L_{pq}:p,q\in P\}$, a set of $n^2$ lines. For $k\ge2$, a rotation $g$ has $|P\cap g(P)|\ge k$ if and only if $\rho(g)$ is a [$k$-rich point](../../../../part-04/lines-in-three-dimensional-euclidean-space/rich-points.md) of $\mathfrak L$, that is, lies on at least $k$ lines of $\mathfrak L$. Every plane contains at most $n$ lines of $\mathfrak L$, and every point lies on at most $n$ of them.

So the motions with many matches of a planar set, translations apart, are the points of space on many lines of a set of $n^2$ lines, of which few lie in a common plane.

## Depends on

- [Rich points of a family of space lines](../../../../part-04/lines-in-three-dimensional-euclidean-space/rich-points.md)

## Proof depends on

None.

## Expansion

A good expansion first finds the place of these statements in the paper of Guth and Katz, who bound the number of the points on at least $k$ lines, and then compares the parametrization with the one in the paper.

## Sources

- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, *Annals of Mathematics* 181 (2015), 155–190, <https://doi.org/10.4007/annals.2015.181.1.2>, in the numbering of arXiv:1011.4105v3, §2, for the use of lines for rotations (not read; unverified). The form given here and its proof are derived here.
