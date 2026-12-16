# Deterministic bounded perturbation positivity principle

For any distribution over probability measures on a Euclidean unit sphere, one deterministic perturbation with size $O(\sqrt N)$ makes negative overlaps rare on average over that distribution.

For a probability measure $\nu$ on $S^{N-1}$ and a measurable $g:S^{N-1}\to\mathbb R$ for which the denominator below is finite, write

$$
d\nu_g(z)=\frac{e^{g(z)}\,d\nu(z)}{\int e^{g(w)}\,d\nu(w)}.
$$

**Corollary (Panchenko, 2007, Corollary 1).** There is an absolute constant $L$ such that, for every $\varepsilon>0$, some $v>0$ has the following property. For every $N\ge1$ and every probability distribution $Q$ on the set of probability measures on $S^{N-1}$, there is a deterministic measurable function $g:S^{N-1}\to\mathbb R$ satisfying

$$
\sup_{z\in S^{N-1}}|g(z)|\le Lv\sqrt N
$$

and

$$
\int \nu_g^{\otimes2}\bigl\{(z^1,z^2):z^1\!\cdot z^2\le-\varepsilon\bigr\}\,dQ(\nu)
\le\varepsilon.
$$

## Depends on

None.

## Proof depends on

- [Uniform random-perturbation positivity principle](uniform-random-perturbation-positivity-principle.md): uniform average positivity for the random Gaussian perturbation
- [Sudakov–Fernique Gaussian comparison inequality](../gaussian-comparison-and-cgmt/sudakov-fernique-comparison-inequality.md): dimension-uniform bound $\mathbb E\sup_z|g_v(z)|=O(v\sqrt N)$ from the canonical metric

## Sources

- D. Panchenko, "A note on Talagrand's positivity principle", *Electronic Communications in Probability* 12 (2007), 401–410, Corollary 1 and equations (12)–(13), [doi:10.1214/ECP.v12-1326](https://doi.org/10.1214/ECP.v12-1326).
