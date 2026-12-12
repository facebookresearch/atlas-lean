# Directional time-constant norm for planar Gamma weights

On a probability space, give each unoriented nearest-neighbor edge of $\mathbb Z^2$ an independent measurable passage time with Gamma law of shape $a>0$ and rate $b>0$. Index an edge by its lower endpoint and the positive coordinate direction along that edge. Let $T(x,y)$ be the infimum of the sums of the weights along all finite nearest-neighbor walks from $x$ to $y$, counting repeated traversals and allowing a walk of length zero.

There exists a deterministic norm $\mu$ on $\mathbb R^2$ such that, for each fixed $v\in\mathbb R^2$, almost surely

$$\lim_{t\to +\infty}\frac{T(0,\lfloor tv\rfloor)}{t}=\mu(v).$$

Here $t$ tends to infinity through real values and the floor is coordinatewise. The exceptional null set may depend on the direction.

## Depends on

- [Planar first-passage metric and time constant](planar-passage-time-and-time-constant.md)

## Proof depends on

Norm laws and nondegeneracy for the deterministic Gamma mean norm, almost-sure limits along lattice directions, and the extension from those limits to the real-time directional limit in the stated rounding convention.

## Expansion

Separate the summability of normalized deviations for each lattice direction from the approximation of a fixed real direction and the passage-time comparison at the rounded endpoints. Do not add a shape theorem or a candidate norm to the hypotheses.

## Sources

- Antonio Auffinger, Michael Damron and Jack Hanson, *50 Years of First-Passage Percolation*, American Mathematical Society, University Lecture Series 68 (2017). In the [first author’s copy, dated 8 November 2015](https://sites.math.northwestern.edu/~auffing/FPPSurvey.pdf), see §1.1 (p. 4), (1.1), for the rounding convention, and §2.1 (begins on p. 8), Theorems 2.1, 2.5 and 2.6, for existence and positivity of the time constant. In the paragraph that introduces (2.4), the authors write: “One can extend Theorem 2.1 with a similar proof to arbitrary directions with rational coordinates.” For arbitrary real directions and real times, see the Cox–Durrett shape theorem in §2.3 (begins on p. 15), Theorem 2.16, (2.6)–(2.8): its ball inclusions apply along each ray. The Gamma law has finite second moment and no atom at zero, so it satisfies (2.6) and (2.7).
