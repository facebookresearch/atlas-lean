# Markov dilation and concave-functional ordering on the simplex

A Markov dilation on a compact convex set $K \subset \mathbb{R}^k$ is a barycenter-preserving Markov kernel $D$ on $K$, and the convex (concave-functional) ordering $\mu \succeq_{\mathrm{cx}} \nu$ compares Borel probability measures on $K$ by their integrals against all continuous convex (equivalently concave) functions.

Let $K \subset \mathbb{R}^k$ ($k \ge 1$) be a nonempty compact convex set equipped with its Borel $\sigma$-algebra $\mathcal{B}(K)$.

1. A *Markov dilation* (or *mean-preserving spread kernel*) on $K$ is a Markov kernel $D : K \times \mathcal{B}(K) \to [0, 1]$ whose barycenter at every point $z \in K$ equals $z$:

$$
\int_K w\,D(z, dw) = z \qquad \text{for every } z \in K.
$$

Given Borel probability measures $\mu, \nu$ on $K$, $\mu$ is a *dilation* of $\nu$ if there exists a Markov dilation $D$ on $K$ such that $\mu = D\nu$, i.e. $\mu(B) = \int_K D(z, B)\,\nu(dz)$ for all $B \in \mathcal{B}(K)$.

2. The *convex order* (equivalently *concave-functional ordering*) on Borel probability measures on $K$ is defined by $\mu \succeq_{\mathrm{cx}} \nu$ if

$$
\int_K \phi(z)\,\mu(dz) \ge \int_K \phi(z)\,\nu(dz) \qquad \text{for every continuous convex } \phi : K \to \mathbb{R},
$$

equivalently $\int_K \psi(z)\,\mu(dz) \le \int_K \psi(z)\,\nu(dz)$ for every continuous concave $\psi : K \to \mathbb{R}$. Applying this inequality to the coordinate linear maps $z \mapsto \pm z_i$ shows that $\mu \succeq_{\mathrm{cx}} \nu$ forces $\mu$ and $\nu$ to share the same barycenter.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Strassen, "The existence of probability measures with given marginals", *Annals of Mathematical Statistics* 36(2) (1965), 423–439, Section 2, [DOI:10.1214/aoms/1177700153](https://doi.org/10.1214/aoms/1177700153).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 2.2, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- R. R. Phelps, *Lectures on Choquet's Theorem*, 2nd ed., Springer Lecture Notes in Mathematics 1757, 2001, Chapter 15, [DOI:10.1007/b76887](https://doi.org/10.1007/b76887).
