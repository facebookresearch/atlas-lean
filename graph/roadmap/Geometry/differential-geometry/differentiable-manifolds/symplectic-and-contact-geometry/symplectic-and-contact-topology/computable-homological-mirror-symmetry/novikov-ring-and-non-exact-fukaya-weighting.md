# Novikov rings, valuation convergence, and non-exact Fukaya weighting

In non-exact symplectic manifolds, infinitely many pseudoholomorphic polygons of unbounded symplectic area can share the same asymptotic corners, so Fukaya operations are weighted by $q^{\operatorname{Area}(u)}$ in the completed Novikov field $\Lambda$ (or evaluated at complexified Kähler parameters $|q| < 1$).

Let $\mathbb K$ be a field and let $q$ be a formal variable of degree $0$.

1. **Universal Novikov field and ring:** The **universal Novikov field** $\Lambda$ over $\mathbb K$ consists of formal real-exponent series

$$
\Lambda = \left\{ \sum_{i=0}^{\infty} a_i q^{\lambda_i} \;\middle|\; a_i \in \mathbb K,\; \lambda_i \in \mathbb R,\; \lim_{i \to \infty} \lambda_i = +\infty \right\}.
$$

Its non-Archimedean valuation $\operatorname{val}\bigl(\sum a_i q^{\lambda_i}\bigr) = \min\{\lambda_i : a_i \neq 0\}$ (with $\operatorname{val}(0) = +\infty$) makes $\Lambda$ a complete valuation field with valuation subring $\Lambda_0 = \{\operatorname{val} \ge 0\}$ and maximal ideal $\Lambda_+ = \{\operatorname{val} > 0\}$.

2. **Area-weighted $A_\infty$ operations:** On a closed symplectic manifold $(M, \omega)$ (with $B$-field $B \in H^2(M; \mathbb R)$), assuming energy-bounded finiteness of rigid $(d+1)$-gon moduli spaces below each cutoff $E > 0$, weighting each rigid polygon $u$ by $q^{\int_S u^*\omega}$ (times flat local-system holonomy along $\partial u$) produces a well-defined element of $\Lambda_0$.

3. **Analytic specialization:** When the polygon counts grow sub-exponentially in area—as for Gaussian area spectra $\operatorname{Area}(u_k) \sim c k^2$ on symplectic tori—substituting $q = \exp(2\pi i \tau)$ with $\tau = b + iA \in \mathbb H$ ($\operatorname{Im}\tau = A > 0$, so $|q| = e^{-2\pi A} < 1$) yields an absolutely convergent holomorphic function of $\tau \in \mathbb H$.

## Depends on

- [Perturbed pseudoholomorphic polygons and $A_\infty$ composition maps $\mu^d$](../exact-and-wrapped-fukaya-categories/perturbed-pseudoholomorphic-polygons-and-a-infinity-maps.md)
- [$A_\infty$-categories and the cohomological category](../a-infinity-structures-and-homological-perturbation/a-infinity-category-and-cohomological-category.md)

## Proof depends on

- [Perturbed pseudoholomorphic polygons and $A_\infty$ composition maps $\mu^d$](../exact-and-wrapped-fukaya-categories/perturbed-pseudoholomorphic-polygons-and-a-infinity-maps.md)
- [$A_\infty$-categories and the cohomological category](../a-infinity-structures-and-homological-perturbation/a-infinity-category-and-cohomological-category.md)

## Sources

- K. Fukaya, Y.-G. Oh, H. Ohta, and K. Ono, *Lagrangian Intersection Floer Theory: Anomaly and Obstruction*, AMS/IP Studies in Advanced Mathematics 46, 2009, §3.1 (Novikov rings and filtered $A_\infty$-algebras), [doi:10.1090/amsip/046.1](https://doi.org/10.1090/amsip/046.1).
- D. Auroux, *A beginner's introduction to Fukaya categories*, Bolyai Soc. Math. Stud. 26, Springer, 2014, 85–136, §1.2 and §2.1, [doi:10.1007/978-3-319-02036-5_3](https://doi.org/10.1007/978-3-319-02036-5_3).
- A. Polishchuk and E. Zaslow, *Categorical mirror symmetry: the elliptic curve*, Adv. Theor. Math. Phys. 2 (1998), 443–470, §2.2, [doi:10.4310/ATMP.1998.v2.n2.a9](https://doi.org/10.4310/ATMP.1998.v2.n2.a9).
