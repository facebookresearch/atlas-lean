# Dvoretzky's theorem on almost-Euclidean sections

Every origin-symmetric convex body $K \subset \mathbb{R}^n$ (equivalently every $n$-dimensional real normed space) admits a $k$-dimensional central section with $k \ge c(\varepsilon)\log n$ that is $(1 + \varepsilon)$-isomorphic to a Euclidean ball.

For every $\varepsilon \in (0, 1)$, there exists a positive constant $c(\varepsilon) > 0$ (Milman's proof achieves $c(\varepsilon) = c_0 \varepsilon^2 / \log(1+1/\varepsilon)$ for an absolute constant $c_0 > 0$) such that for every integer $n \ge 2$ and every $n$-dimensional real normed space $X = (\mathbb{R}^n, \|\cdot\|)$ (equivalently every origin-symmetric compact convex body $K = \{x : \|x\| \le 1\} \subset \mathbb{R}^n$), there exist an integer $k \ge c(\varepsilon) \log n$, a $k$-dimensional linear subspace $E \subseteq \mathbb{R}^n$, and a Euclidean norm $|\cdot|$ on $E$ such that

$$(1 - \varepsilon)|x| \le \|x\| \le (1 + \varepsilon)|x| \qquad \text{for all } x \in E.$$

In particular, the Banach–Mazur distance satisfies $d_{\mathrm{BM}}(E, \ell_2^k) \le (1 + \varepsilon)/(1 - \varepsilon)$. The logarithmic dimension $k = \Theta(\log n)$ is sharp for $X = \ell_\infty^n$ (the $n$-cube $[-1, 1]^n$).

Here a convex body is compact, convex and has nonempty interior. The Banach–Mazur distance is the least $d$ for which some centered ellipsoid $D$ in $E$ satisfies $D\subseteq K\cap E\subseteq dD$. The cube comparison concerns the largest possible dimension for fixed $\varepsilon$.

## Depends on

- [Convex set](../../../convex-set.md)
- [Euclidean space $\mathbb{R}^n$](../../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Normed vector space](../../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Submodule](../../../../../Algebra/modules/submodule.md): use a real linear subspace through zero.
- [Dimension of a finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Existence and uniqueness of John's maximal-volume inscribed ellipsoid](john-maximal-volume-ellipsoid.md): a centered ellipsoid is a linear image of the Euclidean ball.

## Proof depends on

- [John's theorem and Banach–Mazur distance to the Euclidean ball](john-theorem-and-banach-mazur-distance.md): normalize the maximal inscribed ellipsoid to the Euclidean unit ball.
- [Lévy's spherical isoperimetric and concentration of measure inequality](levy-spherical-concentration-of-measure.md): control one direction at a time. The linked concentration estimate is centered at a median.
- [Small nets on the Euclidean unit sphere](small-nets-on-the-euclidean-unit-sphere.md): the number of directions determines the cost of the union bound.
- [Extending norm bounds from a spherical net](extending-norm-bounds-from-a-spherical-net.md): pass from finitely many directions to every direction in the section.
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): sum the failure probabilities over the finite net without assuming independence.

## Expansion

1. In John position, establish $n^{-1/2}|x|\le\|x\|\le |x|$ and $b=\max_{|x|=1}\|x\|=1$. Here $|\cdot|$ is the ambient Euclidean norm before rescaling the section.
2. For uniform probability $\sigma$ on $S^{n-1}$, bound $M=\int\|x\|\,d\sigma(x)$ below by $c\sqrt{(\log n)/n}$ with an absolute $c>0$. Supply the Dvoretzky–Rogers step from the contact decomposition, as outlined on p. 52 of Ball. This should give a lower bound of order $\log n$ for the critical dimension $k^*(K)=n(M/b)^2$.
3. Pass from concentration at a median to concentration at the mean. For a Haar random rotation of a fixed $k$-plane, justify the uniform law of each rotated unit direction. Choose the net radius and tolerance so that, for $k\le c(\varepsilon)k^*(K)$, the inequalities $(1-\varepsilon)M|x|\le\|x\|\le(1+\varepsilon)M|x|$ hold simultaneously on the plane with positive probability. Account for the distortion $1+\varepsilon$, integer rounding and small dimensions.
4. Supply the facet bound from Ball's Theorem 2.1 for the converse estimate on sections of the cube.

## Sources

- Keith Ball, [*An Elementary Introduction to Modern Convex Geometry*](https://library.slmath.org/books/Book31/files/ball.pdf), in *Flavors of Geometry*, MSRI Publications 31 (1997), Lecture 9, Theorem 9.1, pp. 47–48, for the dimension bound and distance, Lemma 9.2 and Theorem 9.3, pp. 49–50, for the net argument, and pp. 51–52 for the mean estimate. See also Lecture 2, pp. 8–11, especially Theorem 2.1 and the cube reformulation.
- A. Dvoretzky, *Some results on convex bodies and Banach spaces*, in *Proc. Internat. Sympos. Linear Spaces (Jerusalem, 1960)*, Jerusalem Academic Press / Pergamon, 1961, 123–160 (not read; unverified).
- V. D. Milman, [*A new proof of A. Dvoretzky's theorem on cross-sections of convex bodies*](https://doi.org/10.1007/BF01086740), Funct. Anal. Appl. 5 (1971), 288–295 (not read; unverified).
- S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, [*Asymptotic Geometric Analysis, Part I*](https://doi.org/10.1090/surv/202), AMS, 2015, Ch. 5, §5.3, Theorem 5.3.1, pp. 176–182 (not read; unverified).
