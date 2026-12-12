# Formal $A_\infty$-deformations and Hochschild obstruction theory

Formal $A_\infty$-deformations of an $A_\infty$-category over $\mathbb K[[q]]$ are governed by the Maurer–Cartan equation in the Gerstenhaber dg-Lie algebra $CC^*(\mathcal A)[1]$, with first-order deformations classified by $HH^2(\mathcal A)$ and step-by-step lifting obstructions lying in $HH^3(\mathcal A)$.

Let $\mathcal A$ be a small $A_\infty$-category over a field $\mathbb K$ with operations $\mu = \sum_{d \ge 1} \mu^d \in CC^2(\mathcal A)$, and let $R = \mathbb K[[q]]$ with maximal ideal $\mathfrak m = (q)$.

1. **Maurer–Cartan correspondence:** A **formal $A_\infty$-deformation** of $\mathcal A$ over $\mathbb K[[q]]$ is a $q$-adically continuous $A_\infty$-structure $\tilde\mu = \mu + \sum_{k=1}^{\infty} q^k \alpha_k$ on $\mathcal A[[q]]$ with $\alpha_k \in CC^2(\mathcal A)$. The family $\tilde\mu$ satisfies the $A_\infty$-relations if and only if $\alpha = \sum_{k=1}^{\infty} q^k \alpha_k \in q CC^2(\mathcal A)[[q]]$ solves the **Maurer–Cartan equation** in the Gerstenhaber dg-Lie algebra $(CC^*(\mathcal A)[1], d_{CC}, [\cdot, \cdot])$:

$$
d_{CC}(\alpha) + \alpha \circ \alpha = 0, \qquad \text{i.e., } d_{CC}(\alpha) + \tfrac{1}{2}[\alpha, \alpha] = 0 \text{ when } \operatorname{char}(\mathbb K) \neq 2.
$$

2. **First-order classification and obstruction classes:** Expanding order by order in $q$, at order $q^1$ one obtains $d_{CC}(\alpha_1) = 0$, so first-order deformations modulo first-order $A_\infty$-gauge equivalences ($\tilde\mu \mapsto \tilde\mu + q\, d_{CC}(\gamma_1)$) stand in bijection with $HH^2(\mathcal A)$. Given a deformation defined modulo $q^r$ ($r \ge 2$), the cochain $\operatorname{obs}_r = \sum_{i=1}^{r-1} \alpha_i \circ \alpha_{r-i} \in CC^3(\mathcal A)$ is a $d_{CC}$-cocycle whose cohomology class $[\operatorname{obs}_r] \in HH^3(\mathcal A)$ vanishes if and only if the deformation lifts to order $q^r$.

3. **Versality and rigidity (Seidel's criterion):** If $HH^2(\mathcal A) = 0$, every formal $A_\infty$-deformation of $\mathcal A$ over $\mathbb K[[q]]$ is gauge-equivalent to the trivial deformation. More generally, suppose $\mathcal A$ carries an auxiliary grading (or finite group action) for which the weight-$k$ Hochschild cohomology satisfies $\dim_{\mathbb K} HH^2(\mathcal A)^{(1)} = 1$ and $HH^2(\mathcal A)^{(k)} = 0$ for all $k \ge 2$ (or every higher-weight class lies in the image of the Euler derivation under reparametrization $q \mapsto \psi(q) \in q\mathbb K[[q]]^\times$); then any two formal deformations with nonzero first-order class in $HH^2(\mathcal A)^{(1)}$ are gauge-equivalent up to a formal change of variable $\psi$.

## Depends on

- [Gerstenhaber algebra structure on Hochschild cohomology](gerstenhaber-algebra-on-hochschild-cohomology.md)
- [$A_\infty$-functors and quasi-equivalences](../a-infinity-structures-and-homological-perturbation/a-infinity-functors-and-quasi-equivalences.md)

## Proof depends on

- [Gerstenhaber algebra structure on Hochschild cohomology](gerstenhaber-algebra-on-hochschild-cohomology.md)
- [$A_\infty$-functors and quasi-equivalences](../a-infinity-structures-and-homological-perturbation/a-infinity-functors-and-quasi-equivalences.md)

## Sources

- P. Seidel, *Homological mirror symmetry for the quartic surface*, Mem. Amer. Math. Soc. 236 (2015), no. 1116, §3 (Deformation theory of $A_\infty$-categories), [doi:10.1090/memo/1116](https://doi.org/10.1090/memo/1116).
- P. Seidel, *Homological mirror symmetry for the genus two curve*, J. Algebraic Geom. 20 (2011), 727–769, §3–4 (Finite determinacy and classification), [doi:10.1090/S1056-3911-10-00550-3](https://doi.org/10.1090/S1056-3911-10-00550-3).
- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Springer, 2009, §6, [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
