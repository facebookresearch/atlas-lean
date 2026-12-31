# Rational cohomology of Eilenberg–MacLane spaces

For every integer $n \ge 1$, the rational cohomology ring $H^*(K(\mathbb{Z}, n); \mathbb{Q})$ is the free graded-commutative $\mathbb{Q}$-algebra on a single generator $u_n$ in degree $n$: an exterior algebra $\Lambda_{\mathbb{Q}}(u_n)$ when $n$ is odd, and a polynomial algebra $\mathbb{Q}[u_n]$ when $n$ is even.

Let $n \ge 1$ and let $K(\mathbb{Z}, n)$ be an Eilenberg–MacLane space. Then as graded $\mathbb{Q}$-algebras:

$$
H^*(K(\mathbb{Z}, n); \mathbb{Q}) \cong \begin{cases} \Lambda_{\mathbb{Q}}(u_n) & \text{if } n \text{ is odd,} \\ \mathbb{Q}[u_n] & \text{if } n \text{ is even,} \end{cases}
$$

where $\deg(u_n) = n$. For $n = 1$, $K(\mathbb{Z}, 1) \simeq S^1$ gives $\Lambda_{\mathbb{Q}}(u_1)$; for $n = 2$, $K(\mathbb{Z}, 2) \simeq \mathbb{CP}^\infty$ gives $\mathbb{Q}[u_2]$. For $n \ge 2$, induction proceeds via the multiplicative cohomological Serre spectral sequence of the path-loop fibration

$$
K(\mathbb{Z}, n - 1) \longrightarrow PK(\mathbb{Z}, n) \longrightarrow K(\mathbb{Z}, n),
$$

whose total space is contractible: when $n - 1$ is odd, the exterior generator $u_{n-1}$ transgresses to a polynomial generator $u_n$ in degree $n$, with $d_n(u_{n-1} u_n^k) = u_n^{k+1}$; when $n - 1$ is even, $d_r = 0$ for $r < n$ because the base is $(n-1)$-connected, $u_n^2 = 0$ over $\mathbb{Q}$ by graded commutativity, and $d_n(u_{n-1}^k) = k u_{n-1}^{k-1} u_n$ is nonzero in characteristic zero for every $k \ge 1$, so $E_{n+1} = \mathbb{Q}$ forces $H^*(K(\mathbb{Z}, n); \mathbb{Q}) = \Lambda_{\mathbb{Q}}(u_n)$.

## Depends on

- [Eilenberg–MacLane space](../../homotopy-theory/is-eilenberg-maclane-space.md)
- [Cohomological Serre spectral sequence](../../spectral-sequences/cohomological-serre-spectral-sequence.md)
- [Filtered cup products on the cohomological Serre pages](../../spectral-sequences/filtered-cup-products-on-the-cohomological-serre-pages.md)

## Proof depends on

- [Eilenberg–MacLane space](../../homotopy-theory/is-eilenberg-maclane-space.md)
- [Cohomological Serre spectral sequence](../../spectral-sequences/cohomological-serre-spectral-sequence.md)
- [The fibre-to-base interchange sign on the Serre second page](../../spectral-sequences/the-fibre-to-base-interchange-sign-on-the-serre-second-page.md)
- [The total-degree Leibniz rule for Serre differentials](../../spectral-sequences/serre-differentials-as-derivations.md)
- [The Serre filtration and the associated graded cup product](../../spectral-sequences/serre-filtration-and-the-associated-graded-cup-product.md)
- [The integral cohomology ring of infinite complex projective space](../../homology-cohomology/infinite-projective-space-cohomology.md)

## Sources

- J.-P. Serre, [“Groupes d'homotopie et classes de groupes abéliens”](https://doi.org/10.2307/1969789), *Annals of Mathematics* **58** (1953), 258–294, Chapter IV, Section 3, Proposition 1.
- J. McCleary, [*A User's Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289), 2nd ed., Cambridge University Press, 2001, Chapter 5, Theorem 5.21.
