# Abbondandolo–Schwarz isomorphism between wrapped Floer and loop-space homology

For any closed smooth manifold $Q$ with a Spin structure (or twisted by the local system of $w_2(Q)$), the wrapped Floer cohomology of a cotangent fiber in $T^*Q$ is isomorphic as a graded ring to the Pontryagin homology of the based loop space $\Omega_q Q$, and symplectic cohomology matches the Chas–Sullivan loop homology of the free loop space $LQ$.

Let $Q$ be a closed connected smooth $n$-dimensional manifold ($n \ge 1$) with a Riemannian metric $g$ and canonical cotangent bundle $(T^*Q, \omega_{\mathrm{can}} = d\lambda)$ with Liouville $1$-form $\lambda = \sum_{i=1}^n p_i\,dq_i$ on the unit disk cotangent bundle $D^*Q$ whose completion is $T^*Q$. Fix a basepoint $q \in Q$ and let $T^*_q Q$ be the cotangent fiber at $q$.

1. **Open-string isomorphism (based loops):** Equipped with the background class $b = \pi^* w_2(Q) \in H^2(T^*Q; \mathbb Z/2)$ (so $b = 0$ whenever $Q$ is Spin), there is a canonical isomorphism of graded associative algebras

$$
HW^*_b(T^*_q Q, T^*_q Q) \xrightarrow{\;\sim\;} H_{-*}(\Omega_q Q; \mathbb Z),
$$

where the right-hand side carries the Pontryagin product induced by concatenation of based loops in $\Omega_q Q$. With trivial background class on $T^*Q$, the right-hand side is twisted by the rank-$1$ $\mathbb Z$-local system $\kappa$ on $\Omega_q Q$ determined by transgression of $w_2(Q)$.

2. **Closed-string Viterbo / Abbondandolo–Schwarz isomorphism (free loops):** Under the same background class $b = \pi^* w_2(Q)$, there is a canonical ring isomorphism

$$
SH^*_b(T^*Q) \xrightarrow{\;\sim\;} H_{n-*}(LQ; \mathbb Z)
$$

identifying the pair-of-pants product on symplectic cohomology with the Chas–Sullivan loop product on the homology of the free loop space $LQ$.

## Depends on

- [Canonical symplectic structure on a cotangent bundle](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Wrapped Floer cohomology via quadratic Hamiltonians and direct limits](../exact-and-wrapped-fukaya-categories/wrapped-floer-cohomology-and-continuation-direct-limit.md)
- [Symplectic cohomology of a Liouville domain](../exact-and-wrapped-fukaya-categories/symplectic-cohomology-of-a-liouville-domain.md)

## Proof depends on

- [Canonical symplectic structure on a cotangent bundle](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Wrapped Floer cohomology via quadratic Hamiltonians and direct limits](../exact-and-wrapped-fukaya-categories/wrapped-floer-cohomology-and-continuation-direct-limit.md)
- [Symplectic cohomology of a Liouville domain](../exact-and-wrapped-fukaya-categories/symplectic-cohomology-of-a-liouville-domain.md)

## Expansion

An expansion of the Abbondandolo–Schwarz isomorphisms breaks into:

- **Legendre transform and quadratic energy functional:** relating the symplectic action functional of $H(q, p) = \frac{1}{2}|p|_g^2 + V(t, q)$ to the Riemannian energy functional $E(\gamma) = \int_0^1 (\frac{1}{2}|\dot\gamma|_g^2 - V(t, \gamma))\,dt$ on the Hilbert manifold $W^{1,2}([0, 1], Q)$ of paths/loops;
- **Hybrid moduli spaces of half-strips / half-cylinders:** defining the Abbondandolo–Schwarz chain map from the Morse complex of $E$ to the Floer complex of $H$ by counting perturbed pseudoholomorphic half-strips (resp. half-cylinders) coupled to negative gradient flowlines of $E$;
- **Action filtration triangularity and ring isomorphism:** showing the hybrid map is upper-triangular with diagonal $\pm 1$ in the action filtration (hence an isomorphism) and matches Pontryagin / Chas–Sullivan products via pair-of-pants / triangle degenerations, incorporating the $w_2(Q)$ orientation twist (Kragh 2013; Abbondandolo–Schwarz 2014 corrigendum).

## Sources

- A. Abbondandolo and M. Schwarz, *On the Floer homology of cotangent bundles*, Comm. Pure Appl. Math. 59 (2006), 254–316, Theorem 1.1, [doi:10.1002/cpa.20090](https://doi.org/10.1002/cpa.20090); *Corrigendum*, Comm. Pure Appl. Math. 67 (2014), 670–691, [doi:10.1002/cpa.21508](https://doi.org/10.1002/cpa.21508).
- A. Abbondandolo and M. Schwarz, *Floer homology of cotangent bundles and the loop product*, Geom. Topol. 14 (2010), 1569–1722, Theorem 1.1, [doi:10.2140/gt.2010.14.1569](https://doi.org/10.2140/gt.2010.14.1569).
- T. Kragh, *Parametrized ring-spectra and the nearby Lagrangian conjecture*, Geom. Topol. 17 (2013), 639–731, §2, [doi:10.2140/gt.2013.17.639](https://doi.org/10.2140/gt.2013.17.639).
