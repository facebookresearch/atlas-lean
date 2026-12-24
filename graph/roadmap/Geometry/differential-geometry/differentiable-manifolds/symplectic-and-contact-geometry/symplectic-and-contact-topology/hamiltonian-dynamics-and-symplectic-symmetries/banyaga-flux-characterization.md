# Banyaga's flux characterization of Hamiltonian isotopies

Let $(M, \omega)$ be a closed symplectic manifold of dimension $2n$ with $n \ge 1$.
Let $\{\psi_t\}_{t \in [0,1]}$ be a smooth symplectic isotopy with
$\psi_0 = \operatorname{id}_M$. It is homotopic through symplectic isotopies
with both endpoints fixed to a Hamiltonian isotopy if and only if its flux
vanishes:

$$
\widetilde{\operatorname{Flux}}([\{\psi_t\}]) = 0 \in H^1_{\mathrm{dR}}(M; \mathbb R).
$$

For the flux homomorphism on the identity component $\operatorname{Symp}_0(M, \omega)$
with values in $H^1_{\mathrm{dR}}(M; \mathbb R)/\Gamma_\omega$, where
$\Gamma_\omega$ is the flux group, the kernel is the Hamiltonian diffeomorphism group:

$$
\ker(\operatorname{Flux}) = \operatorname{Ham}(M, \omega).
$$

## Depends on

- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](hamiltonian-diffeomorphism-group.md)
- [The Flux homomorphism and the flux group](flux-homomorphism-and-flux-group.md)

## Proof depends on

- [The Flux homomorphism and the flux group](flux-homomorphism-and-flux-group.md)
- [Moser's stability theorem](../linear-and-local-symplectic-geometry/moser-stability-theorem.md)
- [Hodge decomposition theorem](../../../riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/hodge-decomposition-theorem.md)

## Expansion

- Existence of smoothly varying primitives for a smooth family of exact $1$-forms.
- For an isotopy of zero flux, existence of a symplectic isotopy homotopic to the constant identity path relative to its endpoints, with the same instantaneous cohomology classes $[\iota_{X_t}\omega]$ as the given isotopy, where $X_t = \dot\psi_t \circ \psi_t^{-1}$.

## Sources

- A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme symplectique*, Comment. Math. Helv. 53 (1978), 174–227, Proposition II.3.2, [doi:10.1007/BF02566074](https://doi.org/10.1007/BF02566074).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §10.2 (Characterization of Hamiltonian isotopies and the Flux conjecture).
