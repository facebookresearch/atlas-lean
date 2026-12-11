# Fivefold covering by disjoint open balls

Let $n\ge1$ and let $\mathcal F$ be a family of open Euclidean balls $B(x,r)=\{y:|y-x|<r\}$ of positive radius in $\mathbb R^n$. Suppose the union of the family is bounded. There is a finite or countably infinite subfamily $\mathcal G\subseteq\mathcal F$ of pairwise disjoint balls such that

$$
\bigcup_{B\in\mathcal F}B\ \subseteq\ \bigcup_{B\in\mathcal G}5B,
\qquad 5B(x,r)=B(x,5r).
$$

It is the selected **original** balls that are disjoint, not their enlargements. The empty family has the empty selection. Remark 2.16(3) states that the same conclusion holds if only the radii are uniformly bounded, even when the union is unbounded; the notes refer elsewhere for this extension.

Without a bound on the radii the conclusion can fail. The balls $B(0,i)$ for integers $i\ge1$ cover $\mathbb R^n$, but all contain the origin. A disjoint selection has at most one member, and no single $B(0,5i)$ covers $\mathbb R^n$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Open ball in a pseudometric space](../../Topology/metric-spaces/metric-open-ball.md): in the bounded-union case, at step $i$ consider only balls disjoint from the previous selections. Stop if none remain. Otherwise their radii have a finite positive supremum $d_i$; choose an eligible ball $B(x_i,r_i)$ with $r_i>d_i/2$. No largest radius is needed.
- [Euclidean Volume](../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): a ball of radius $s$ has volume $\omega_n s^n$, where $\omega_n$ is the volume of the unit ball. Thus any fixed positive lower bound on the radii gives a positive lower bound on the selected volumes, whereas their bounded union lies inside one ball of finite volume.
- [Measure](../measures/measures-and-countable-additivity/measures/measure.md): if the process is infinite and an original ball of radius $r>0$ never meets a selection, it remains eligible at every step. Hence $r_i>r/2$ for every $i$. Each selected ball then has volume at least that of $B(0,r/2)$, so countable additivity would give an infinite total inside a bounded set of finite volume. In the terminating case a ball missed by every selection would contradict the stopping rule.
- [Real $n$-space with the Euclidean norm](../../Analysis/function-spaces/radial-sobolev-embedding/rn.md): for an original ball $B(x,r)$, take the first selected ball it meets. It was eligible at that step, so $r\le d_i<2r_i$. For an intersection point $z$ and any $y\in B(x,r)$, the triangle inequality gives $|y-x_i|\le |y-x|+|x-z|+|z-x_i|<2r+r_i<5r_i$. Thus the entire original ball is in that one open dilate.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§2.2, Theorem 2.15 and proof, pp. 41–42](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=44); [Remarks 2.16(3)–(4), pp. 42–43](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=45).
