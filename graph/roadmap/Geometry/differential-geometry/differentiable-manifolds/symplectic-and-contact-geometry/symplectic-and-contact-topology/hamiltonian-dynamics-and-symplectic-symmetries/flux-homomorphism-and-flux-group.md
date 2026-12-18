# The Flux homomorphism and the flux group

The Flux homomorphism measures the net symplectic area swept out by loops along a symplectic isotopy, mapping the universal cover of the identity component of symplectomorphisms into first de Rham cohomology.

Let $(M, \omega)$ be a closed symplectic manifold of dimension $2n$ ($n \ge 1$), and let $\widetilde{\operatorname{Symp}}_0(M, \omega)$ be the universal cover of the identity component $\operatorname{Symp}_0(M, \omega)$, whose elements are homotopy classes $[\{\psi_t\}]$ of smooth symplectic isotopies $\psi_t$ ($t \in [0, 1]$) with $\psi_0 = \operatorname{id}_M$ rel endpoints.

1. Writing $X_t = \dot\psi_t \circ \psi_t^{-1}$ for the generating symplectic vector field, each $1$-form $\iota_{X_t}\omega$ is closed, and the **Flux homomorphism**

    $$
    \widetilde{\operatorname{Flux}} : \widetilde{\operatorname{Symp}}_0(M, \omega) \to H^1_{\mathrm{dR}}(M; \mathbb R), \qquad \widetilde{\operatorname{Flux}}(\{\psi_t\}) = \left[\int_0^1 \iota_{X_t}\omega\,dt\right]
    $$

    depends only on the homotopy class of $\{\psi_t\}$ rel endpoints, is a group homomorphism, and evaluates on any smooth $1$-cycle $\gamma : S^1 \to M$ as the symplectic area $\int_{[0,1]\times S^1} \Psi^*\omega$ of the cylinder $\Psi(t, s) = \psi_t(\gamma(s))$.

2. The **flux group** is the image of the fundamental group of $\operatorname{Symp}_0(M, \omega)$ under $\widetilde{\operatorname{Flux}}$:

    $$
    \Gamma_\omega = \widetilde{\operatorname{Flux}}\bigl(\pi_1(\operatorname{Symp}_0(M, \omega))\bigr) \subseteq H^1_{\mathrm{dR}}(M; \mathbb R).
    $$

    The map $\widetilde{\operatorname{Flux}}$ descends to a surjective group homomorphism

    $$
    \operatorname{Flux} : \operatorname{Symp}_0(M, \omega) \to H^1_{\mathrm{dR}}(M; \mathbb R)/\Gamma_\omega.
    $$

## Depends on

- [Symplectic vector fields and Cartan's magic formula](../linear-and-local-symplectic-geometry/symplectic-vector-field-and-cartan-formula.md)
- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](hamiltonian-diffeomorphism-group.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Proof depends on

- [Symplectic vector fields and Cartan's magic formula](../linear-and-local-symplectic-geometry/symplectic-vector-field-and-cartan-formula.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §10.2 (The Flux homomorphism and flux group).
- A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme symplectique*, Comment. Math. Helv. 53 (1978), 174–227, [doi:10.1007/BF02566074](https://doi.org/10.1007/BF02566074).
