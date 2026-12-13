# Riesz–Markov–Kakutani representation of the dual of $C_0(X)$

Let $X$ be a locally compact Hausdorff space, and let $C_0(X)$ be the space of continuous real-valued functions $f$ on $X$ that vanish at infinity, in the sense that $\{x \in X : |f(x)| \ge \varepsilon\}$ is compact for every $\varepsilon > 0$, with the norm $\|f\| = \sup_{x \in X} |f(x)|$. A signed Radon measure on $X$ is a finite signed measure $\mu$ on the Borel sets of $X$ whose total variation $|\mu| = \mu^+ + \mu^-$ is inner regular: $|\mu|(E) = \sup\{|\mu|(K) : K \subseteq E,\ K \text{ compact}\}$ for every Borel set $E$. Let $M(X)$ be the space of signed Radon measures on $X$, with the norm $\|\mu\| = \sup \sum_{k=1}^n |\mu(E_k)|$, the supremum taken over all finite families $E_1, \ldots, E_n$ of pairwise disjoint Borel sets.

Then for every bounded linear functional $\rho$ on $C_0(X)$ there is a unique $\mu \in M(X)$ such that

$$
\rho(f) = \int_X f \, d\mu \qquad \text{for all } f \in C_0(X),
$$

and $\|\rho\| = \|\mu\|$. Thus $\mu \mapsto \big(f \mapsto \int_X f \, d\mu\big)$ is an isometric isomorphism of the Banach space $M(X)$ onto the dual of $C_0(X)$.

## Depends on

- [Jordan decomposition of a finite signed measure](../../signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md)
- [Regular measures](../../measures/regular-measures/radon-measures/regular.md)

## Proof depends on

None.

## Related topics

- [Regular signed measure representing a bounded real functional](signed-riesz-measure.md): the case of a compact Hausdorff space
- [Exact variation norm of signed integration](norm-signed-integral-dual-eq-total-varia.md): the norm identity for a compact Hausdorff space

## Sources

- W. Arveson, *Notes on measure and integration in locally compact spaces*, lecture notes, University of California, Berkeley, 25 March 1996, <https://math.ou.edu/~jalbert/courses/Arveson_rieszMarkov.pdf>: §1, Radon measures and inner regularity, pp. 2–3; §5, the space $C_0(X)$, Theorem 5.2 and the remarks after it (uniqueness, the space $M(X)$ of signed Radon measures and its norm, and the isometric isomorphism with the dual of $C_0(X)$, citing H. L. Royden, *Real Analysis*, 3rd ed., Macmillan (1988), Chapter 13, §5), pp. 19–22.
