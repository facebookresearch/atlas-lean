# Markov dilation and concave-functional ordering

Let $k \ge 1$, and let
$K \subset \mathbb{R}^k$ be a nonempty compact convex set with its Borel $\sigma$-algebra. For
Borel probability measures $\mu$ and $\nu$ on $K$:

1. a Markov dilation on $K$ is a Markov kernel $D$ on $K$ such that the probability measure
   $D(z, \cdot)$ has barycenter $z$ at every $z \in K$, that is,
   $\int_K w \, D(z, dw) = z$;
2. $\mu$ is a dilation of $\nu$ if $\mu = D\nu$ for a Markov dilation $D$ on $K$, that is,
   $\mu(B) = \int_K D(z, B) \, \nu(dz)$ for every Borel set $B \subseteq K$;
3. $\mu$ dominates $\nu$ in the convex order, written $\mu \succeq_{\mathrm{cx}} \nu$, if
   $\int_K \phi \, d\mu \ge \int_K \phi \, d\nu$ for every continuous convex function
   $\phi \colon K \to \mathbb{R}$.

Compactness of $K$ makes every integral above finite; the conditions $k \ge 1$ and that $K$ is
nonempty and convex belong to the setting of the definition and are not used by it.

## Sources

- P. Cartier, J. M. G. Fell and P.-A. Meyer, *Comparaison des mesures portées par un ensemble convexe compact*, Bull. Soc. Math. France 92 (1964), 435–445, in the publisher's posting on Numdam, the version read: barycenters in Section 1 (p. 437), the order by continuous convex functions in Theorem 1 (p. 437) and Section 3 (p. 441), and dilations in Section 4 (p. 442); these are stated there for positive Radon measures on a compact convex subset of a locally convex space, metrizable in Section 4, with the dilated measure written $\nu = T\mu$ and the order written $\mu \prec \nu$.
