# E2-term and differentials of the mod-$p$ Adams spectral sequence for homotopy groups

Let $p$ be a prime. All homology and cohomology groups in this statement have coefficients in $\mathbb{Z}/(p)$. Let $X$ be a connective spectrum such that $H^*(X)$ has finite type as a module over the [mod-$p$ Steenrod algebra](steenrod-algebra.md) $\mathcal{A}_p$. Fix a [mod-$p$ Adams resolution of a spectrum](adams-resolution.md) $(X_s, K_s, f_s)$ for $X$. Write $E = H\mathbb{Z}/(p)$ for the mod-$(p)$ Eilenberg–Mac Lane spectrum. Applying stable homotopy groups to the Adams tower gives an [exact couple](../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md) whose associated [spectral sequence](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md) $E_r^{s,t}(X)$ satisfies:

1. for all integers $s \ge 0$ and $t \in \mathbb{Z}$,

$$
E_2^{s,t}(X) \cong \operatorname{Ext}_{\mathcal{A}_p}^{s,t}(H^*(X), \mathbb{Z}/(p)),
$$

where $s$ is the Adams filtration, $t$ is the internal degree and $t - s$ is the stem. Here $\operatorname{Ext}_{\mathcal{A}_p}^{s,t}(H^*(X), \mathbb{Z}/(p))$ is the cohomology of the complex obtained by applying $\operatorname{Hom}_{\mathcal{A}_p}(-, \mathbb{Z}/(p))$ to the free $\mathcal{A}_p$-resolution $0 \leftarrow H^*(X) \leftarrow H^*(K_0) \leftarrow H^*(\Sigma K_1) \leftarrow H^*(\Sigma^2 K_2) \leftarrow \cdots$. The case $s = 0$ is included. The integer $t - s$ may be negative. If $H^*(X) = 0$ then $E_2^{s,t}(X) = 0$ for all $s$ and $t$.
2. for each integer $r \ge 1$, the differential has bidegree $(r, r - 1)$,

$$
d_r \colon E_r^{s,t}(X) \longrightarrow E_r^{s+r, t+r-1}(X),
$$

. The case $r = 1$ is included.

## Depends on

- [Mod-p Adams resolution of a spectrum](adams-resolution.md)
- [Mod-p Steenrod algebra](steenrod-algebra.md)
- [Exact couples](../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)
- [Spectral sequence pages and indexing](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)

## Proof depends on

- [Mod-p Adams resolution of a spectrum](adams-resolution.md)
- [Exact couples](../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)
- [Spectral sequence pages and indexing](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)

## Expansion

- Prove that $H_*(X) = \pi_*(E \wedge X)$ for $E = H\mathbb{Z}/(p)$ (stated without proof in Ravenel, Section 2.1, Proposition 2.1.2(a), p. 42).
- Prove that $H^*(X) = [X, E]$ (stated without proof in Ravenel, Section 2.1, Proposition 2.1.2(b), p. 42).
- Prove that $H^*(E) = \mathcal{A}_p$ (stated without proof in Ravenel, Section 2.1, Proposition 2.1.2(c), p. 42).
- Prove that for $K$ a locally finite wedge of suspensions of $E$, $\pi_*(K)$ is a graded $\mathbb{Z}/(p)$-vector space with one generator for each wedge summand; more precisely, $\pi_*(K) = \operatorname{Hom}_{\mathcal{A}_p}(H^*(K), \mathbb{Z}/(p))$ (stated without proof in Ravenel, Section 2.1, Proposition 2.1.2(d), p. 42).
- Prove that a map $X \to K$ to a locally finite wedge $K$ of suspensions of $E$ is equivalent to a locally finite collection of elements of $H^*(X)$ in the appropriate dimensions (stated without proof in Ravenel, Section 2.1, Proposition 2.1.2(e), p. 42).
- Prove that every locally finite collection of elements of $H^*(X)$ determines a map from $X$ to a locally finite wedge $K$ of suspensions of $E$ (stated without proof in Ravenel, Section 2.1, Proposition 2.1.2(e), p. 42).
- Prove that if a locally finite collection of elements of $H^*(X)$ generates $H^*(X)$ as an $\mathcal{A}_p$-module, then the corresponding map $f \colon X \to K$ to a locally finite wedge $K$ of suspensions of $E$ induces a surjection $H^*(f)$ in cohomology (stated without proof in Ravenel, Section 2.1, Proposition 2.1.2(f), p. 42).
- Prove that $E \wedge X$ is a wedge of suspensions of $E$ with one wedge summand for each $\mathbb{Z}/(p)$-generator of $H^*(X)$ (stated without proof in Ravenel, Section 2.1, Proposition 2.1.2(g), p. 42).
- Prove that $H^*(E \wedge X) = \mathcal{A}_p \otimes H^*(X)$ (stated without proof in Ravenel, Section 2.1, Proposition 2.1.2(g), p. 42).
- Prove that the map $X \to E \wedge X$ obtained by smashing $X$ with $S^0 \to E$ induces the $\mathcal{A}_p$-module structure map $\mathcal{A}_p \otimes H^*(X) \to H^*(X)$ in cohomology, and that this map is surjective (stated without proof in Ravenel, Section 2.1, Proposition 2.1.2(g), p. 42).
- Prove that the coboundary $\delta$ of the complex obtained by applying $\operatorname{Hom}_{\mathcal{A}_p}(-, \mathbb{Z}/(p))$ to the resolution of $H^*(X)$ is the differential $d_1$ of the spectral sequence (stated without proof in Ravenel, Section 2.1, proof of Theorem 2.1.1(a), p. 46).

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Section 2.1, Theorem 2.1.1(a), pp. 41-46.
