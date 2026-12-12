# Finite equal-label measure identity for posterior replicas

Let $d,k,m$ be natural numbers with $k,m\ge1$ and $k+m\le d-2$. Take Gaussian or sphere base, a measurable nonnegative density $f$ bounded everywhere by a finite constant, its tilted measure $\nu=f\mu_0$ (not assumed to be a probability), its explicit label density $D$, and its tilted fiber $F^f_{A,y}$ as in the linked definitions. Write $\gamma_k$ for the law of independent standard Gaussian rows, $dy$ for Lebesgue measure on $\mathbb R^k$, and $u=(u_0,\dots,u_m)$. For every measurable $H(A,y,u)\in[0,\infty]$, in the extended nonnegative reals,

$$
\begin{aligned}
&\int D(A,y)^{m+1}\int H(A,y,u)\,d(F^f_{A,y})^{\otimes(m+1)}(u)\,dy\,d\gamma_k(A)\\
&\quad=(2\pi)^{-km/2}\int (V(u)^{-1})^k
   \int H(A,Au_0,u)\,d\gamma_{k,u}(A)\,d\nu^{\otimes(m+1)}(u).
\end{aligned}
$$

The left integral with $H=1$ is finite. The inner draws are independent under the chosen fiber, and the right-hand reciprocal includes the extended value at $V(u)=0$.

## Depends on

- [Explicit tilted fibers for Gaussian and spherical priors](tilted-projection-fiber.md)
- [Gaussian rows constrained to equal replica labels](constrained-replica-rows.md)

## Proof depends on

None.

## Expansion

Link the finite base-measure estimates, the two limits of the same smoothed equal-label measure (the fiber and projected-row orders), and the tilt normalization identities. The existing ambient Gram estimate assumes different support and growth hypotheses; it does not replace the two-base-law inverse volume bound.

## Sources

- [Pinned statement of both integrals and finiteness](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L160-L179)
- [Named proof `equalLabelMeasureIdentity` and its two supporting lemmata](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Measures/EqualLabelIdentity.lean#L24-L59)
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25)
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, Theorem 3.3, pp. 14–17](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
