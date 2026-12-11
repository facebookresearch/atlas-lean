# Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves

A $J$-holomorphic curve is a smooth map from a Riemann surface into an almost complex manifold whose differential is complex-linear, meaning it lies in the kernel of the nonlinear Cauchy–Riemann operator $\bar\partial_J$.

Let $(\Sigma, j)$ be a Riemann surface (a smooth real $2$-manifold with integrable complex structure $j$, possibly with boundary or punctures) and let $(M, \omega)$ be a symplectic manifold with an $\omega$-tame (or $\omega$-compatible) almost complex structure $J$.

1. For any smooth map $u : \Sigma \to M$, the **nonlinear Cauchy–Riemann operator** $\bar\partial_J u \in \Omega^{0,1}(\Sigma, u^*TM)$ is the $(0, 1)$-part of the differential $du$:

    $$
    \bar\partial_J u = \frac{1}{2}\bigl(du + J(u) \circ du \circ j\bigr).
    $$

    In a local holomorphic coordinate $z = s + it$ on $\Sigma$ (with $j\partial_s = \partial_t$), the equation $\bar\partial_J u = 0$ is the first-order nonlinear elliptic system $\partial_s u + J(u)\,\partial_t u = 0$.

2. A smooth map $u : (\Sigma, j) \to (M, J)$ is a **$J$-holomorphic (pseudoholomorphic) curve** if $\bar\partial_J u = 0$.

3. Choosing a metric $g_\Sigma$ compatible with $j$ (with area form $\mathrm{dvol}_\Sigma$) and the metric $g_J(v, w) = \frac{1}{2}(\omega(v, Jw) + \omega(w, Jv))$ on $M$, the **Dirichlet energy**

    $$
    E(u) = \frac{1}{2} \int_\Sigma |du|_J^2\,\mathrm{dvol}_\Sigma
    $$

    is invariant under conformal changes of $g_\Sigma$ in the conformal class of $j$.

## Depends on

- [Global tame and compatible almost complex structures on symplectic manifolds](tame-and-compatible-almost-complex-structures-on-manifolds.md)
- [Two-forms as fields of bilinear forms](../../weinstein-conjecture/two-form.md)

## Proof depends on

- [Global tame and compatible almost complex structures on symplectic manifolds](tame-and-compatible-almost-complex-structures-on-manifolds.md)

## Sources

- M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347, [doi:10.1007/BF01388806](https://doi.org/10.1007/BF01388806), §1.1 (Pseudoholomorphic curves in almost complex manifolds).
- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), Chapter 2, §2.1–2.2 (The Cauchy–Riemann operator and energy).
