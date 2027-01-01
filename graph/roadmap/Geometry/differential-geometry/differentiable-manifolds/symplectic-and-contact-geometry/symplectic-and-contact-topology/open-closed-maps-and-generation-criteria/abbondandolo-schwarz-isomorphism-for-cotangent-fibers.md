# Abbondandolo–Schwarz isomorphism between wrapped Floer and loop-space homology

For any closed connected oriented smooth manifold $Q$ with a Spin structure (or twisted by the local system of $w_2(Q)$), the wrapped Floer cohomology of a cotangent fiber in $T^*Q$ is isomorphic as a graded ring to the Pontryagin homology of the based loop space $\Omega_q Q$, and symplectic cohomology matches the Chas–Sullivan loop homology of the free loop space $LQ$.

Let $Q$ be a closed connected oriented smooth $n$-dimensional manifold ($n \ge 1$) with a Riemannian metric $g$ and canonical cotangent bundle $(T^*Q, \omega_{\mathrm{can}} = d\lambda)$ with Liouville $1$-form $\lambda = \sum_{i=1}^n p_i\,dq_i$ on the unit disk cotangent bundle $D^*Q$ whose completion is $T^*Q$. Fix a basepoint $q \in Q$ and let $T^*_q Q$ be the cotangent fiber at $q$.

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
- [Lagrangian action of a quadratic mechanical Hamiltonian](quadratic-cotangent-lagrangian-action.md)
- [Sharp action bound for a cotangent lift](quadratic-cotangent-action-bound.md)
- [Hybrid moduli space for the cotangent Morse–Floer comparison](cotangent-morse-floer-hybrid-space.md)
- [Action rigidity for periodic hybrid trajectories](periodic-hybrid-action-rigidity.md)

## Expansion

Throughout, $Q$ is closed, connected and oriented. The quadratic Legendre transform and action bound give the variational comparison. The half-strip and half-cylinder spaces specify the hybrid boundary problem, and periodic action rigidity identifies the only possible trajectory at the diagonal action level. The remaining steps are:

- **Hybrid chain map:** Verify the generator and grading correspondence, then establish transversality, compactness, coherent orientations, and the breaking and gluing identities that make the signed counts into chain maps in both boundary settings.
- **Action-filtration isomorphism:** Choose nondegenerate Floer data in both settings, so that every one-periodic orbit, respectively every Hamiltonian chord between the chosen fibres, is nondegenerate. Establish the fixed-end version of diagonal rigidity and the regularity of stationary solutions in both settings. Show that the resulting signed matrices are triangular in the action ordering with diagonal entries $\pm1$, and justify inversion using the finiteness below each action bound that nondegeneracy gives. Without it this finiteness fails: for zero potential every constant loop has action zero.
- **Products and the orientation twist:** Prove that the triangle and pair-of-pants comparisons, via the respective moduli-space degenerations or cobordisms, identify the Pontryagin and Chas–Sullivan products. Identify the quadratic Floer models with the wrapped and symplectic cohomology groups in the stated gradings. Account for the integral signs associated with $w_2(Q)$, including the background class $b=\pi^*w_2(Q)$ and the transgressed local system in the trivial-background based-loop comparison.

## Sources

- A. Abbondandolo and M. Schwarz, *On the Floer homology of cotangent bundles*, Comm. Pure Appl. Math. 59 (2006), 254–316, Theorem 1.1, [doi:10.1002/cpa.20090](https://doi.org/10.1002/cpa.20090); *Corrigendum*, Comm. Pure Appl. Math. 67 (2014), 670–691, [doi:10.1002/cpa.21508](https://doi.org/10.1002/cpa.21508).
- A. Abbondandolo and M. Schwarz, *Floer homology of cotangent bundles and the loop product*, Geom. Topol. 14 (2010), 1569–1722, Theorem 1.1, [doi:10.2140/gt.2010.14.1569](https://doi.org/10.2140/gt.2010.14.1569).
- T. Kragh, *Parametrized ring-spectra and the nearby Lagrangian conjecture*, Geom. Topol. 17 (2013), 639–731, §2, [doi:10.2140/gt.2013.17.639](https://doi.org/10.2140/gt.2013.17.639).
