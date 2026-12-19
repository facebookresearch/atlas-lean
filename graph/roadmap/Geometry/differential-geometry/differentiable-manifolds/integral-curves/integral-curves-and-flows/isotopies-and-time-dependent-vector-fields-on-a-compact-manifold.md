# Isotopies and time-dependent vector fields on a compact manifold

Let $M$ be a compact smooth manifold without boundary. A smooth isotopy here is a smooth map $\rho:M\times\mathbb R\to M$ such that each $\rho_t=\rho(\cdot,t)$ is a diffeomorphism and $\rho_0=\mathrm{id}_M$. A smooth time-dependent vector field is a smooth family $V_t(p)\in T_pM$ for $(p,t)\in M\times\mathbb R$.

These isotopies and vector fields are in one-to-one correspondence, specified by

$$\frac{d}{dt}\rho_t(p)=V_t(\rho_t(p))\qquad(p\in M,\ t\in\mathbb R).$$

## Depends on

- [Diffeomorphism of class C^n](../../diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md): take $n=\infty$.
- [Smooth vector fields](../../symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md): for each fixed time.
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness of the entire manifold.

## Proof depends on

- [Compactly supported vector fields are complete](maximal-mintegral-curve-domain-eq-univ-o.md): for the autonomous field on $M\times\mathbb R$ cut off outside a bounded time interval.
- [Local flow](exists-mem-nhds-ioo-prod-subset-maximal.md)
- [The flow is continuous](continuous-on-maximal-mflow.md)
- [Composition of flow maps](../integral-curves-of-vector-fields/maximal-mflow-add.md)
- [Bij On maximal MFlow](../integral-curves-of-vector-fields/bij-on-maximal-mflow.md)

## Expansion

Integrate the autonomous field $(V_s,1)$ on $M\times\mathbb R$, cut off outside a bounded time window, and patch the windows by uniqueness. Prove that the resulting flow depends smoothly on the initial point and the time, so that $\rho$ is smooth, and obtain the inverse of each $\rho_t$ from the flow run from time $t$ back to $0$. Conversely, set $V_t=\dot\rho_t\circ\rho_t^{-1}$ and prove joint smoothness of $(p,t)\mapsto\rho_t^{-1}(p)$ by the inverse function theorem. Check that the two constructions are mutually inverse.

## Related topics

- [Vector fields on compact manifolds are complete](maximal-mflow-domain-eq-univ-of-compact.md): completeness for a time-independent field.

## Sources

- Ana Cannas da Silva, [*Lectures on Symplectic Geometry*](https://people.math.ethz.ch/~acannas/Papers/lsg.pdf#page=43), Lecture Notes in Mathematics 1764, Springer, author’s revision of January 2006, Introduction, p. 2 (smoothness conventions), and §6.1, p. 35, Definition 6.1 and the correspondence preceding Definition 6.2 (compact manifold case).
