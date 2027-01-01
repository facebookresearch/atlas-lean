# Sobolev coordinates of the radial projection

Let $B$ be the open unit ball of $\mathbb R^n$, with $n\ge2$. Consider radial projection onto the unit sphere, $P(x)=x/|x|$ for $x\ne0$, with a value on the sphere assigned at the origin. The map is discontinuous there. Nevertheless, for each component $P_j$ and each coordinate direction $e_i$, there is a Lebesgue-null subset of the $(n-1)$-dimensional hyperplane $e_i^\perp$ such that for every base point $z$ outside it, $t\mapsto P_j(z+t e_i)$ is absolutely continuous on every compact interval $[a,b]$ with $z+[a,b]e_i\subset B$.

For $1\le p<n$, $P_j\in W^{1,p}(B)$ for every $j$. Its weak partial derivatives are represented away from the origin by the classical formula

$$
\partial_i P_j(x)=\frac{\delta_{ij}}{|x|}-\frac{x_i x_j}{|x|^3},\qquad 1\le i,j\le n,
$$

which belongs to $L^p(B)$ as a function of $x$. Here $\delta_{ij}$ is one for $i=j$ and zero otherwise.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Absolutely continuous function on an interval](../absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)

## Proof depends on

- [Nikodym’s characterization by absolute continuity on coordinate lines](nikodym-characterization-on-coordinate-lines.md): identifies the classical line derivatives with the weak partial derivatives from their integrability.
- [An integrable bound for radial projection derivatives](integrable-bound-for-radial-projection-derivatives.md): computes the classical partial derivatives off the origin and gives an $L^p$ majorant for $1\le p<n$.

## Expansion

The [derivative bound](integrable-bound-for-radial-projection-derivatives.md) supplies the off-origin calculation and the $L^p$ estimate near the origin. It remains to show that the line based at $z=0$ is the only one that can meet the singularity, justify absolute continuity on the other coordinate segments, and apply Nikodym’s characterization on relatively compact subballs to identify the weak partial derivatives on $B$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §2.6, [Example 2.40, p. 60](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=63).
