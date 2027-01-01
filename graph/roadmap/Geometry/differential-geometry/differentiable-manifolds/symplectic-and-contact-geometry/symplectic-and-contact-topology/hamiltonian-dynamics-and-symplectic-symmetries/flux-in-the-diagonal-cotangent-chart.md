# Flux in the cotangent chart of the diagonal

Let $(M,\omega)$ be a closed symplectic manifold of dimension $2n$, $n\ge1$. Fix a symplectomorphism from a neighborhood of the diagonal in $(M\times M,(-\omega)\oplus\omega)$ to a neighborhood of the zero section of $(T^*M,-d\lambda_{\mathrm{can}})$, taking $(x,x)$ to $(x,0)$. Here $\lambda_{\mathrm{can}}$ is the tautological one-form.

Let $\varphi_t$, $0\le t\le1$, be a smooth symplectic isotopy starting at the identity. Assume each graph $\{(x,\varphi_t(x)):x\in M\}$ lies in this neighborhood and maps to the graph of a smooth closed one-form $\alpha_t$ on $M$. With $X_t=\dot\varphi_t\circ\varphi_t^{-1}$, the flux of this path is

$$
\left[\int_0^1\iota_{X_t}\omega\,dt\right]=-[\alpha_1]
\quad\text{in }H^1_{\mathrm{dR}}(M;\mathbb R).
$$

The minus sign uses the order $(x,\varphi_t(x))$ of the graph and the convention $-d\lambda_{\mathrm{can}}$ on the cotangent bundle. This is an equality before quotienting by the flux group.

## Depends on

- [The flux homomorphism and the flux group](flux-homomorphism-and-flux-group.md)
- [Canonical symplectic structure on a cotangent bundle](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Generating functions for Lagrangians and symplectomorphisms](../linear-and-local-symplectic-geometry/generating-functions-for-lagrangians-and-symplectomorphisms.md): the local graph chart.

## Proof depends on

- [Stokes' theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)
- [De Rham's theorem](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-theorem.md)

## Expansion

Check the source for the sign convention. When computing the boundary integral, distinguish the projection of the graph in cotangent coordinates from its first coordinate in the original product.

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, DOI 10.1093/oso/9780198794899.001.0001. The formula with these sign choices is derived in the contributing change.
