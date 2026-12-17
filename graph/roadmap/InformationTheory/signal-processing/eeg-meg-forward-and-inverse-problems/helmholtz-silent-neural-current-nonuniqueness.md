# Helmholtz non-uniqueness of electrically and magnetically silent currents

In any bounded volume conductor, nontrivial compactly supported smooth primary currents exist that produce identically zero scalp electric potential, zero exterior magnetic field, or both simultaneously, proving the continuous EEG/MEG inverse problem is fundamentally non-unique.

**Theorem (Helmholtz 1853).** Let $\Omega \subset \mathbb{R}^3$ be a bounded connected Lipschitz domain.

1. **Electrically silent currents (general conductivity):** For any uniformly elliptic conductivity $\sigma \in L^\infty(\Omega)$ and any compactly supported smooth vector potential $\psi \in C_c^\infty(\Omega; \mathbb{R}^3)$ with $\nabla \times \psi \not\equiv 0$, the nonzero primary current $J^p = \nabla \times \psi$ satisfies $\nabla \cdot J^p = 0$ in $\Omega$ and vanishes on $\partial\Omega$, so the unique zero-mean EEG potential is $V \equiv 0$ everywhere in $\Omega$ and on $\partial\Omega$.
2. **Simultaneously EEG- and MEG-silent currents (homogeneous conductivity):** Suppose $\sigma(x) \equiv \sigma_0 > 0$ is constant on $\Omega$. For any nonzero scalar potential $u \in C_c^\infty(\Omega)$, define the nonzero irrotational primary current $J^p = \nabla u$. Then $V = u / \sigma_0$ solves the EEG Neumann boundary-value problem with $V|_{\partial\Omega} \equiv 0$, and the total current vanishes identically everywhere:

$$
J = J^p - \sigma_0 \nabla V = \nabla u - \nabla u \equiv 0 \qquad \text{in } \Omega,
$$

so **both** the boundary electric potential $V|_{\partial\Omega} \equiv 0$ and the exterior magnetic field $B|_{\mathbb{R}^3 \setminus \overline{\Omega}} \equiv 0$ vanish identically.

**Proof sketch.** For part 1, $\int_\Omega (\nabla \times \psi) \cdot \nabla\varphi\,dx = 0$ for all $\varphi \in C^\infty(\overline{\Omega})$ by integration by parts (since $\psi$ has compact support in $\Omega$ and $\nabla \cdot (\nabla \times \psi) = 0$), so $V \equiv 0$ by uniqueness of the weak EEG solution. For part 2, $V = u / \sigma_0 \in C_c^\infty(\Omega)$ satisfies $\nabla \cdot (\sigma_0 \nabla V) = \Delta u = \nabla \cdot J^p$ and $V = \partial_n V = 0$ on $\partial\Omega$; hence $J = J^p - \sigma_0 \nabla V \equiv 0$, making the Biot–Savart integral $B(r)$ identically zero outside $\Omega$.

## Depends on

- [Quasistatic Maxwell volume-conductor model for EEG and MEG](quasistatic-maxwell-volume-conductor-model.md)
- [Existence and uniqueness of the quasistatic EEG potential up to reference](eeg-poisson-uniqueness-up-to-reference.md)

## Proof depends on

- [Quasistatic Maxwell volume-conductor model for EEG and MEG](quasistatic-maxwell-volume-conductor-model.md)
- [Existence and uniqueness of the quasistatic EEG potential up to reference](eeg-poisson-uniqueness-up-to-reference.md)
- [The Biot–Savart law from the vector potential of a steady current](../../../Physics/fields-electromagnetism/magnetostatics-and-induction/biot-savart-law.md)

## Sources

- H. Helmholtz, "Ueber einige Gesetze der Vertheilung elektrischer Ströme in körperlichen Leitern mit Anwendung auf die thierisch-elektrischen Versuche", *Annalen der Physik* 165(6) (1853), 211–233, [doi:10.1002/andp.18531650603](https://doi.org/10.1002/andp.18531650603), and Part II, *Annalen der Physik* 165(7) (1853), 353–377, [doi:10.1002/andp.18531650702](https://doi.org/10.1002/andp.18531650702).
- M. Hämäläinen et al., "Magnetoencephalography — theory, instrumentation, and applications", *Reviews of Modern Physics* 65(2) (1993), 413–497, Section V.A, [doi:10.1103/RevModPhys.65.413](https://doi.org/10.1103/RevModPhys.65.413).
- G. Dassios and A. S. Fokas, *Electroencephalography and Magnetoencephalography*, de Gruyter, 2020, Chapter 6, [doi:10.1515/9783110547535](https://doi.org/10.1515/9783110547535).
