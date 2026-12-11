# Seifert surface, Seifert's algorithm, and three-ball Seifert genus

A Seifert surface for an oriented smooth knot $K \subset S^3$ is a compact connected oriented smoothly embedded surface $F \subset S^3$ with $\partial F = K$, and the minimum genus of such surfaces is the Seifert genus $g_3(K)$.

Let $K \subset \mathbb{R}^3 \subset S^3$ be a smooth oriented knot. A *Seifert surface* for $K$ is a compact connected oriented $2$-dimensional smooth submanifold $F \subset S^3$ with oriented boundary $\partial F = K$. Every oriented knot diagram $D$ with $c(D)$ crossings and $O(D)$ Seifert circles in its oriented smoothing $D_{\alpha_{\mathrm{or}}}$ produces a canonical Seifert surface $F_D$ by *Seifert's algorithm* (1935): cap the $O(D)$ Seifert circles by disjoint nested disks in $\mathbb{R}^3$ and attach $c(D)$ half-twisted oriented bands at the crossings. The resulting connected oriented surface has Euler characteristic $\chi(F_D) = O(D) - c(D)$ and genus

$$
g(F_D) = \frac{1 - \chi(F_D)}{2} = \frac{c(D) - O(D) + 1}{2} \in \mathbb{N}.
$$

Because $K$ has one boundary component, $O(D) - c(D)$ is always odd, so $g(F_D)$ is a nonnegative integer. The *three-ball Seifert genus* (or *classical genus*) of $K$ is

$$
g_3(K) = \min\bigl\{g(F) : F \subset S^3 \text{ is a Seifert surface for } K\bigr\} \in \mathbb{N},
$$

which is an ambient-isotopy invariant of $K$ satisfying $g_3(K) \le g(F_D)$ for every diagram $D$ of $K$, with $g_3(K) = 0$ if and only if $K$ is the unknot.

## Depends on

- [Oriented smooth knot](../knots-links-and-ambient-isotopy/knot.md)
- [Kauffman smoothing states of a link diagram](../combinatorial-link-polynomials/kauffman-smoothing-states.md)

## Proof depends on

None.

## Sources

- H. Seifert, *Über das Geschlecht von Knoten*, Math. Ann. 110 (1935), no. 1, 571-592, Section 1, [doi:10.1007/BF01448044](https://doi.org/10.1007/BF01448044).
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 2, Theorem 2.2, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).
