# Loops of symplectomorphisms with prescribed flux classes

Let $(M,\omega)$ be a closed symplectic manifold, and let $(\alpha_t)_{t\in[0,1]}$ be a smooth family of closed one-forms on $M$ with

$$
\int_0^1\alpha_t\,dt=0 .
$$

Put $A_t=\int_0^t\alpha_\tau\,d\tau$, let $Y_t$ be the vector field with $\iota_{Y_t}\omega=A_t$, and for fixed $t$ let $s\mapsto\theta_t^s$ be the flow of $Y_t$, so that $\frac{\partial}{\partial s}\theta_t^s=Y_t\circ\theta_t^s$ and $\theta_t^0=\operatorname{id}_M$. Then:

1. $(s,t,x)\mapsto\theta_t^s(x)$ is smooth, every $\theta_t^s$ is a symplectomorphism, and $\theta_0^s=\theta_1^s=\operatorname{id}_M$ for every $s\in[0,1]$. So $(\theta_t^1)_{t\in[0,1]}$ is a loop of symplectomorphisms at $\operatorname{id}_M$, and it is homotopic to the constant loop through symplectic isotopies with both endpoints fixed.
2. Let $Z_t=\bigl(\tfrac{\partial}{\partial t}\theta_t^1\bigr)\circ(\theta_t^1)^{-1}$ be the vector field that generates this loop. Then, for every $t\in[0,1]$,

    $$
    [\iota_{Z_t}\omega]=[\alpha_t]\in H^1_{\mathrm{dR}}(M;\mathbb R).
    $$

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [The Flux homomorphism and the flux group](flux-homomorphism-and-flux-group.md), for the vector field of an isotopy and its closed one-forms
- [De Rham complex and de Rham cohomology](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)

## Proof depends on

- [Symplectic vector fields and Cartan's magic formula](../linear-and-local-symplectic-geometry/symplectic-vector-field-and-cartan-formula.md), for flows of vector fields with a closed contraction
- [Vector fields on compact manifolds are complete](../../../integral-curves/integral-curves-and-flows/maximal-mflow-domain-eq-univ-of-compact.md)
- [Smooth dependence on initial data](../../../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md), for the smoothness in the parameter $t$
- [The Flux homomorphism and the flux group](flux-homomorphism-and-flux-group.md), for the invariance of the flux under homotopies with fixed endpoints

## Expansion

Compare the construction with the proof of the characterization of Hamiltonian isotopies in the cited textbook.

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, doi:10.1093/oso/9780198794899.001.0001, §10.2: background, for the characterization of Hamiltonian isotopies by the flux.
- The statement in this form and its proof are derived here.
