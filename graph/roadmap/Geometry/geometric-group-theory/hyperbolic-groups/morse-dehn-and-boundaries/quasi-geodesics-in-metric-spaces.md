# Quasi-geodesics in metric spaces

A $(\lambda, \varepsilon)$-quasi-geodesic in a metric space $(X, d)$ is a $(\lambda, \varepsilon)$-quasi-isometric embedding of a real (or integer) interval into $X$, generalizing geodesics to maps that preserve distances up to multiplicative and additive distortion.

**Definition.** Let $(X, d)$ be a metric space, let $\lambda \ge 1$ and $\varepsilon \ge 0$ be real constants, and let $I \subseteq \mathbb{R}$ be an interval (or a discrete interval $I \cap \mathbb{Z}$). A map $\gamma : I \to X$ is a **$(\lambda, \varepsilon)$-quasi-geodesic** if for all $s, t \in I$,

$$
\frac{1}{\lambda}|s - t| - \varepsilon \le d\bigl(\gamma(s), \gamma(t)\bigr) \le \lambda |s - t| + \varepsilon.
$$

According to whether $I$ is a compact interval $[a, b]$, a half-line $[0, \infty)$, or all of $\mathbb{R}$, $\gamma$ is called a **quasi-geodesic segment**, a **quasi-geodesic ray**, or a **quasi-geodesic line**, respectively. Continuity is not required in the definition; in a geodesic metric space, every $(\lambda, \varepsilon)$-quasi-geodesic segment lies within bounded Hausdorff distance of a continuous tame $(\lambda, \varepsilon')$-quasi-geodesic with the same endpoints (Bridson–Haefliger, Lemma III.H.1.11).

## Depends on

- [Quasi-isometric embedding](../../../metric-geometry/coarse-geometry/quasi-isometries/is-quasi-isometric-embedding.md)
- [Geodesic segment](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Proof depends on

None.

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter I.8, Definition I.8.22 and Chapter III.H, Lemma III.H.1.11.
- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Chapter 7 (Section 7.3).
