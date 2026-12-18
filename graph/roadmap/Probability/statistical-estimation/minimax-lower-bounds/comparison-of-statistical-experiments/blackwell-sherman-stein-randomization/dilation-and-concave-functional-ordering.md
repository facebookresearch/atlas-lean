# Markov dilation and concave-functional ordering on a compact convex set

Markov dilations, dilations of probability measures and the convex order on a compact convex set.

Let $k \ge 1$, and let $K \subset \mathbb{R}^k$ be a nonempty compact convex set with its Borel $\sigma$-algebra. For Borel probability measures $\mu$ and $\nu$ on $K$:

1. a *Markov dilation* on $K$ is a Markov kernel $D$ on $K$ such that the probability measure $D(z, \cdot)$ has barycenter $z$ at every $z \in K$, that is, $\int_K w \, D(z, dw) = z$;
2. $\mu$ is a *dilation* of $\nu$ if $\mu = D\nu$ for a Markov dilation $D$ on $K$, that is, $\mu(B) = \int_K D(z, B)\,\nu(dz)$ for every Borel set $B \subseteq K$;
3. $\mu$ dominates $\nu$ in the *convex order*, written $\mu \succeq_{\mathrm{cx}} \nu$, if $\int_K \phi \, d\mu \ge \int_K \phi \, d\nu$ for every continuous convex function $\phi \colon K \to \mathbb{R}$.

Compactness of $K$ makes every integral above finite.

## Sources

- P. Cartier, J. M. G. Fell and P.-A. Meyer, "Comparaison des mesures portées par un ensemble convexe compact", *Bulletin de la Société Mathématique de France* 92 (1964), 435–445, read in the publisher's posting on Numdam: barycenters in Section 1 (p. 437), the order by continuous convex functions in Theorem 1 (p. 437) and Section 3 (p. 441), and dilations in Section 4 (p. 442), stated there for positive Radon measures on a compact convex subset of a locally convex space, metrizable in Section 4.
- V. Strassen, "The existence of probability measures with given marginals", *Annals of Mathematical Statistics* 36(2) (1965), 423–439, Section 2, [DOI:10.1214/aoms/1177700153](https://doi.org/10.1214/aoms/1177700153).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 2.2, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- R. R. Phelps, *Lectures on Choquet's Theorem*, 2nd ed., Springer Lecture Notes in Mathematics 1757, 2001, Chapter 15, [DOI:10.1007/b76887](https://doi.org/10.1007/b76887).
