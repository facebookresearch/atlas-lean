# Morse lemma (stability of quasi-geodesics)

In any $\delta$-hyperbolic geodesic metric space, every $(\lambda, \varepsilon)$-quasi-geodesic segment stays within a uniform Hausdorff distance $R(\delta, \lambda, \varepsilon)$ of every geodesic segment sharing its endpoints, independent of the segment's length.

**Theorem (Morse Lemma / Stability of Quasi-Geodesics).** For every $\delta \ge 0$, $\lambda \ge 1$, and $\varepsilon \ge 0$, there exists a constant $R = R(\delta, \lambda, \varepsilon) \ge 0$ such that for every $\delta$-hyperbolic geodesic metric space $(X, d)$, every $(\lambda, \varepsilon)$-quasi-geodesic segment $\gamma : [a, b] \to X$, and every geodesic segment $[\gamma(a), \gamma(b)]$ joining its endpoints, the Hausdorff distance satisfies

$$
d_{\mathrm{Haus}}\bigl(\gamma([a, b]),\, [\gamma(a), \gamma(b)]\bigr) \le R.
$$

That is, every point on $\gamma([a, b])$ lies within distance $R$ of $[\gamma(a), \gamma(b)]$, and every point on $[\gamma(a), \gamma(b)]$ lies within distance $R$ of $\gamma([a, b])$.

**Proof outline.** Put $\delta' = \max(4\delta, 1)$, so that every geodesic triangle in $X$ is $\delta'$-slim ([equivalence of the hyperbolicity conditions](rips-slim-triangles-equivalence.md)). First replace $\gamma$ by a tame continuous $(\lambda, \varepsilon')$-quasi-geodesic $\tilde{\gamma} : [a, b] \to X$ with the same endpoints, at bounded Hausdorff distance from $\gamma$, whose subpath lengths are linearly bounded by chord lengths: a subpath whose endpoints have distance $s$ has length at most $k_1 s + k_2$. The constants $\varepsilon'$, $k_1$, $k_2$ and the bound on the Hausdorff distance depend only on $\lambda$ and $\varepsilon$ (Bridson–Haefliger, Lemma III.H.1.11). For any rectifiable path $c$ of length $L$ joining the endpoints of a geodesic $[p, q]$ in a $\delta'$-slim space, every point on $[p, q]$ lies within distance $\delta' \log_2 \max(1, L) + 1$ of $c$: halve $c$ repeatedly until its pieces are shorter than $2$, and use slimness once for each halving (Bridson–Haefliger, Proposition III.H.1.6).

*The geodesic stays near the path.* Let $D$ be the largest distance from a point of $[\gamma(a), \gamma(b)]$ to $\tilde{\gamma}$, attained at $z$. On each side of $z$ take the point of $[\gamma(a), \gamma(b)]$ at distance $2D$ from $z$, or the endpoint of $[\gamma(a), \gamma(b)]$ if that is nearer, and connect it to $\tilde{\gamma}$ by a shortest segment; this has length at most $D$, and length $0$ for an endpoint. The two segments and the subpath of $\tilde{\gamma}$ between them form a detour that avoids the open ball of radius $D$ about $z$. By the estimate for paths, its length $\ell$ satisfies $D \le \delta' \log_2 \max(1, \ell) + 1$, that is, $\max(1, \ell) \ge 2^{(D - 1)/\delta'}$. On the other hand, the subpath joins points at distance at most $6D$, so $\ell \le (6 k_1 + 2) D + k_2$ by tameness. Comparing the exponential lower bound with the linear upper bound yields a uniform bound $D \le D_0(\delta, \lambda, \varepsilon)$ for the distance from $[\gamma(a), \gamma(b)]$ to $\tilde{\gamma}$.

*The path stays near the geodesic.* Choose points $x_0 = \gamma(a), x_1, \dots, x_m = \gamma(b)$ in this order along $[\gamma(a), \gamma(b)]$, consecutive ones at distance at most $1$, and times $t_0 = a, t_1, \dots, t_m = b$ with $d(\tilde{\gamma}(t_i), x_i) \le D_0$. Every time in $[a, b]$ lies between $t_i$ and $t_{i+1}$ for some $i$. The points $\tilde{\gamma}(t_i)$ and $\tilde{\gamma}(t_{i+1})$ are within distance $2 D_0 + 1$, so the subpath of $\tilde{\gamma}$ between them has length at most $k_1 (2 D_0 + 1) + k_2$, and each of its points is within distance $D_0 + k_1 (2 D_0 + 1) + k_2$ of $[\gamma(a), \gamma(b)]$. Both bounds, enlarged by the distance between $\gamma$ and $\tilde{\gamma}$, are uniform in $(\delta, \lambda, \varepsilon)$.

## Background

- [Word-hyperbolicity is a quasi-isometry invariant](../hyperbolicity-is-a-quasi-isometry-invariant.md): primary application of the Morse lemma to quasi-isometries between Cayley graphs.

## Depends on

- [Quasi-geodesics in metric spaces](quasi-geodesics-in-metric-spaces.md)
- [Equivalence of Rips slim triangles and Gromov four-point hyperbolicity](rips-slim-triangles-equivalence.md)
- [Geodesic metric space](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-space.md)

## Proof depends on

- [Quasi-geodesics in metric spaces](quasi-geodesics-in-metric-spaces.md)
- [Equivalence of Rips slim triangles and Gromov four-point hyperbolicity](rips-slim-triangles-equivalence.md)
- [Geodesic segment](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.H, Proposition III.H.1.6, Theorem III.H.1.7, and Lemma III.H.1.11.
- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory* (S. M. Gersten, ed.), MSRI Publications 8, Springer, 1987, 75–263, [DOI 10.1007/978-1-4613-9586-7_3](https://doi.org/10.1007/978-1-4613-9586-7_3), Section 7.2.
- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Chapter 7 (Section 7.3).
