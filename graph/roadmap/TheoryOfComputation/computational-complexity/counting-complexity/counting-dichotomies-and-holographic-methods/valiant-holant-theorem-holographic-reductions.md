# Valiant's Holant Theorem for holographic reductions

Any invertible $2 \times 2$ linear transformation $T \in \mathrm{GL}_2(\mathbb{C})$ leaves every bipartite Holant partition function invariant when acting covariantly on left row signatures and contravariantly on right column signatures, preserving $\mathrm{Holant}(\Omega; \mathcal{F} \mid \mathcal{G})$.

## Statement

Let $G = (U, W, E)$ be a finite bipartite graph, let $\mathcal{F}$ and $\mathcal{G}$ be signature sets assigned to $U$ and $W$ respectively, and let $T \in \mathrm{GL}_2(\mathbb{C})$ be any invertible $2 \times 2$ complex matrix. Viewing each left signature $f \in \mathcal{F}$ of arity $d$ as a covariant row vector with transformed signature $f T = f \cdot T^{\otimes d}$, and each right signature $g \in \mathcal{G}$ of arity $d$ as a contravariant column vector with transformed signature $T^{-1} g = (T^{-1})^{\otimes d} \cdot g$, we have

$$
\mathrm{Holant}\bigl(G;\; \mathcal{F} \mid \mathcal{G}\bigr) = \mathrm{Holant}\bigl(G;\; \mathcal{F} T \mid T^{-1} \mathcal{G}\bigr).
$$

Whenever every transformed signature in $\mathcal{F} T$ and $T^{-1} \mathcal{G}$ is realizable by a planar matchgate, $\mathrm{Holant}(G; \mathcal{F} \mid \mathcal{G})$ is computable in polynomial time on planar bipartite graphs via the FKT Pfaffian algorithm.

## Proof

Express $\mathrm{Holant}(G; \mathcal{F} \mid \mathcal{G})$ as the contraction of the tensor product $\bigotimes_{u \in U} f_u$ with $\bigotimes_{w \in W} g_w$ along the $|E|$ edges of $G$. Inserting the identity matrix $I_2 = T T^{-1}$ along every edge $e \in E$ multiplies the left tensor by $T^{\otimes |E|}$ and the right tensor by $(T^{-1})^{\otimes |E|}$. Because each edge is incident to exactly one vertex in $U$ and one in $W$, these edge-wise factors distribute across vertices as $\bigotimes_{u \in U} (f_u T^{\otimes \deg(u)})$ contracted with $\bigotimes_{w \in W} ((T^{-1})^{\otimes \deg(w)} g_w)$, which equals $\mathrm{Holant}(G; \mathcal{F} T \mid T^{-1} \mathcal{G})$.

## Depends on

- [Holant problems and planar matchgate signatures](holant-problems-and-matchgates.md)
- [FKT Pfaffian algorithm for counting perfect matchings in planar graphs](fkt-pfaffian-planar-perfect-matchings.md)

## Proof depends on

- [Holant problems and planar matchgate signatures](holant-problems-and-matchgates.md)
- [FKT Pfaffian algorithm for counting perfect matchings in planar graphs](fkt-pfaffian-planar-perfect-matchings.md)

## Sources

- L. G. Valiant, "Holographic algorithms", *SIAM Journal on Computing* 37(5):1565–1594, 2008, Theorem 4.1, [https://doi.org/10.1137/070682575](https://doi.org/10.1137/070682575).
- J.-Y. Cai and X. Chen, *Complexity Dichotomies for Counting Problems, Volume 1: Boolean Domain*, Cambridge University Press, 2017, Theorem 1.2, [https://doi.org/10.1017/9781107477063](https://doi.org/10.1017/9781107477063).
