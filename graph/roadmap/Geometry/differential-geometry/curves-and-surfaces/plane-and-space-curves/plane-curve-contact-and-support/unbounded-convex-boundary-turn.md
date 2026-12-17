# An unbounded convex boundary turns by at most half a revolution

Let $K\subset\mathbb R^2$ be an unbounded closed convex set with nonempty interior, where convexity means that $K$ contains the segment between any two of its points. Suppose $\gamma:\mathbb R\to\mathbb R^2$ is a smooth regular embedding with image $\partial K$ and is proper, meaning that inverse images of compact sets are compact. Orient it so that moving a sufficiently small positive distance along the left normal at any boundary point enters the interior of $K$. Here the left normal is the counterclockwise rotation of the oriented unit tangent $T(t)=\gamma'(t)/\|\gamma'(t)\|$ by $\pi/2$. The region $K$ contains a ray. For any ray $\{a+rv:r\ge 0\}\subset K$ with $\|v\|=1$, choose $\alpha\in\mathbb R$ with $v=(\cos\alpha,\sin\alpha)$. Then $T(t)=(\cos\theta(t),\sin\theta(t))$ for a continuous monotone angle $\theta:\mathbb R\to[\alpha-\pi,\alpha]$. Thus the tangent directions traverse an interval of that closed semicircle, and the total unsigned turn is at most $\pi$: the supremum of $\sum_{i=1}^{m}|\theta(t_i)-\theta(t_{i-1})|$ over all integers $m\ge 1$ and real parameters $t_0<\cdots<t_m$ is at most $\pi$.

## Depends on

- [Tangent-angle lift](../hopf-s-umlaufsatz/is-tangent-angle-lift.md)

## Proof depends on

- [A line at one-sided contact is tangent](one-sided-line-contact.md)

## Sources

- A. Petrunin and S. Zamora Barrera, "What is differential geometry?: curves and surfaces", lecture notes (2025), arXiv:2012.11814v7, §3F, Proposition 3.17(b) and its proof, pp. 33–35, and Corollary 3.18(b), p. 34.
