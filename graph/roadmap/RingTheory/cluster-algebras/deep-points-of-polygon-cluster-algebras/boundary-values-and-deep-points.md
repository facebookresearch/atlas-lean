# Boundary values that extend to a deep point of a polygon cluster algebra

Let $k$ be a field. Number the vertices of a convex $N$-gon clockwise from $1$ to $N$, where $N\ge3$. Use a generator $x_{i,j}$ for every segment joining vertices $i<j$. The polygon cluster algebra with boundary coefficients is obtained from the polynomial ring in these generators over $\mathbb Z$ by imposing the Ptolemy relations

$$
x_{i,h}x_{j,\ell}=x_{i,j}x_{h,\ell}+x_{i,\ell}x_{j,h}\qquad(i<j<h<\ell)
$$

and inverting the generators on the boundary edges. A $k$-point is a unital ring homomorphism from this algebra to $k$. It is **deep** if every triangulation contains an internal diagonal whose generator maps to zero; equivalently, the point belongs to no cluster torus.

When $N$ is odd there are no deep points. When $N$ is even, prescribe nonzero values $a_i$ on the edges $(i,i+1)$ for $1\le i<N$ and $a_N$ on $(1,N)$. They extend to a deep point if and only if

$$
\frac{a_1a_3\cdots a_{N-1}}{a_2a_4\cdots a_N}=(-1)^{(N+2)/2}.
$$

The extension $p$ is unique when it exists. For an internal diagonal with $i<j$, it has $p(x_{i,j})=0$ if $j-i$ is even. If $j-i=2t+1$ is odd, its value is

$$
p(x_{i,j})=(-1)^t\frac{\prod_{u=0}^t a_{i+2u}}{\prod_{u=0}^{t-1} a_{i+1+2u}}.
$$

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) gives the polygon's Plücker algebra from the Ptolemy relations, before the boundary generators are made units (Beyer–Muller, v1, §3.1, pp. 7–8).
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md) gives the polynomial ring over $\mathbb Z$ in the generators $x_{i,j}$.
- [Field](../../../Algebra/rings-and-fields/field.md) supplies the inverses in (3.2)–(3.3), and [Induced map on localizations away from an element](../../ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/exists-ring-hom-away-comp-eq.md) applies to evaluation at a point where the product of the boundary values is nonzero (v1, pp. 8–9).
- [Cluster variables of a seed pattern](../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md) are realized here by the polygon diagonals, with clusters indexed by triangulations, as recalled from Fomin–Zelevinsky in Theorem 3.1 (v1, p. 8).

## Proof depends on

- Corollary 3.2 (v1, pp. 8–9) identifies points with Ptolemy assignments having nonzero boundary values and identifies depth with meeting every triangulation in a vanishing diagonal.
- Lemma 3.5 (v1, pp. 9–10) forces a vanishing side in each triangle at a deep point and forces the remaining side to vanish if two sides vanish.
- Lemma 3.6 (v1, p. 10) characterizes depth by the vanishing of $x_{i,j}$ exactly when $j-i$ is even, including the closing edge when it has even index difference.
- The proof of Theorem 3.7 (v1, p. 11) uses the quadrilateral Ptolemy relation and restriction to the two subpolygons cut off by a nonvanishing diagonal to obtain the alternating ratios.

## Expansion

Formalize the even and odd cases of Theorem 3.7 with the boundary generators inverted, keeping the cyclic closing edge in the boundary condition.

## Sources

- James Beyer and Greg Muller, [*Deep points of cluster algebras*](https://doi.org/10.1093/imrn/rnaf027), *International Mathematics Research Notices* **2025**, no. 4, article rnaf027. Locators for [arXiv:2403.15589v1](https://arxiv.org/abs/2403.15589v1): cluster varieties and Definition 2.3, pp. 4–5; polygon algebras, Theorem 3.1 and Corollary 3.2, pp. 7–9; Lemmas 3.5–3.6, pp. 9–10; Theorem 3.7, (3.2)–(3.3) and proof, pp. 10–11.
