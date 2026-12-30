# A shortest path has an arc of large turn in an almost constant direction

**Proposition (Lebedeva and Petrunin).** For every $\varepsilon > 0$ there is a $\delta > 0$ with this property: whenever $\gamma \colon [a, b] \to \Sigma$ is a minimizing geodesic of a smooth strongly [convex surface](convex-surfaces-and-their-convergence.md) $\Sigma \subset \mathbb R^3$, some interval $[a', b'] \subseteq [a, b]$ and some unit vector $u$ satisfy, for the [turns](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/total-bending/polygonal-samples.md),

$$
\operatorname{TotCurv}(\gamma|_{[a', b']}) > \delta \cdot \operatorname{TotCurv} \gamma
$$

and $\angle(\dot\gamma(t), u) < \varepsilon$ for every $t \in [a', b']$. For $\varepsilon = 1/10$ one can take $\delta = 100^{-100}$.

The page reads the interval $[a, b]$ as nondegenerate, $a < b$.

## Expansion

Pages needed: the source's Lemma 6.2, on curves whose velocity keeps almost constant angles with two vectors that are far from parallel, whose proof the source omits; its Lemma 6.3, on a subarc of an almost straight minimizing geodesic at an almost constant angle to the chord, with its proof (pp. 8–9); the two steps of the proof on p. 9 that it states without argument, the case $\alpha_1 \le 2\varepsilon$ or $\alpha_1 \ge \pi - 2\varepsilon$ and the bound $\varepsilon/3 < \angle(v_{\gamma_1'}, v_{\gamma_0'}) < \pi - \varepsilon/3$ for small $\delta$; and the computation of $\delta = 100^{-100}$ for $\varepsilon = 1/10$, which the source leaves as straightforward.

## Depends on

- [Convex surfaces and their convergence](convex-surfaces-and-their-convergence.md)
- [Measuring bend by sampling a traversal](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/total-bending/polygonal-samples.md)

## Proof depends on

- [A shortest path splits into almost straight arcs](shortest-paths-split-into-almost-straight-arcs.md): the subdivisions into almost straight arcs

## Sources

- N. Lebedeva and A. Petrunin, *On the total curvature of minimizing geodesics on convex surfaces*, St. Petersburg Math. J. 29 (2018), no. 1, 139–153, doi:[10.1090/spmj/1485](https://doi.org/10.1090/spmj/1485) (not read; unverified); read in arXiv:1511.07911v3, whose numbering and pages are used, <https://arxiv.org/abs/1511.07911v3>: §6, Proposition 6.1, p. 8, and its proof, pp. 9–10, with Lemmas 6.2 and 6.3, p. 8.
