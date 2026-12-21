# Directional time-constant norm for planar Gamma weights

Give each unoriented nearest-neighbor edge of $\mathbb Z^2$ an independent measurable Gamma passage time of shape $a>0$ and rate $b>0$. Index an edge by its lower endpoint and positive coordinate direction. For lattice points $x,y$, let $T(x,y)$ be the infimum of the sums of the weights along all finite nearest-neighbor walks from $x$ to $y$, counting repeated traversals and allowing a length-zero walk.

There exists a deterministic norm $\mu$ on $\mathbb R^2$ such that for each fixed $v\in\mathbb R^2$, almost surely

$$
\lim_{t\to+\infty}\frac{T(0,\lfloor tv\rfloor)}{t}=\mu(v).
$$

The floor is coordinatewise, and $t$ tends to infinity through the reals. The assertion includes $v=0$, and it does not require the exceptional null set to be independent of $v$. No candidate norm or shape theorem is a hypothesis.

## Depends on

- [Passage Time](../passage-time.md)
- [Gamma Environment](../gamma-environment.md)
- [Lattice Floor](../lattice-floor.md)
- [Is Time Constant](../is-time-constant.md)

## Proof depends on

- [Planar Gamma time-constant norm on lattice directions](planar-gamma-lattice-time-constant.md)
- [Cox–Durrett shape inclusions for planar Gamma weights](planar-gamma-passage-ball-inclusions.md), used at radii proportional to $t$ along the fixed ray.
- [Passage time from a vertex to itself](../passage-time-self.md), for the zero direction.

## Sources

- A. Auffinger, M. Damron and J. Hanson, *50 Years of First-Passage Percolation*, AMS University Lecture Series 68 (2017); [authors’ copy dated 8 November 2015](https://sites.math.northwestern.edu/~auffing/FPPSurvey.pdf), §1.1, (1.1) for the floor convention (p. 4); §2.1, Theorems 2.1, 2.5 and 2.6 and (2.4) for the norm (pp. 8–11); §2.3, Theorem 2.16 and (2.6)–(2.8), and the explanation of convergence along rays after Remark 2.19 (pp. 15–16).
