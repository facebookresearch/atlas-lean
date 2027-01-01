# Abouzaid's $A_\infty$-equivalence $CW^*_b(T^*_q Q) \simeq C_{-*}(\Omega_q Q)$

For any closed smooth manifold $Q$ and basepoint $q \in Q$, the wrapped Floer $A_\infty$-algebra of the cotangent fiber $T^*_q Q$ (twisted by the background class $\pi^* w_2(Q)$) is $A_\infty$-quasi-equivalent to the differential graded algebra of chains on the based Moore loop space $\Omega_q Q$.

Let $Q$ be a closed connected smooth $n$-dimensional manifold ($n \ge 1$), let $q \in Q$, and let $b = \pi^* w_2(Q) \in H^2(T^*Q; \mathbb Z/2)$ be the pullback of the second Stiefel–Whitney class of $Q$. Let $C_{-*}(\Omega_q Q)$ denote the differential graded algebra of normalized cubical chains on the Moore based loop space $\Omega_q Q$ (with strictly associative concatenation product and cohomological grading $|\sigma| = -\dim(\sigma)$).

1. **Chain-level $A_\infty$-equivalence:** There exists an $A_\infty$-quasi-isomorphism over $\mathbb Z$

$$
CW^*_b(T^*_q Q, T^*_q Q) \xrightarrow{\;\sim\;} C_{-*}(\Omega_q Q)
$$

inducing on cohomology the Abbondandolo–Schwarz ring isomorphism $HW^*_b(T^*_q Q, T^*_q Q) \cong H_{-*}(\Omega_q Q)$. Equivalently, for trivial background class on $T^*Q$, there is an $A_\infty$-quasi-equivalence $CW^*(T^*_q Q, T^*_q Q) \xrightarrow{\sim} C_{-*}(\Omega_q Q; \kappa)$ with the $\mathbb Z$-local system $\kappa$ transgressed from $w_2(Q)$.

2. **Functor from embedded exact Lagrangians:** More generally, if $Q$ embeds as a closed exact Lagrangian in a Liouville manifold $\widehat W$ with $w_2(Q) = b|_Q$, counting holomorphic strips and half-strips with boundary on $Q$ defines an $A_\infty$-functor $\mathcal W_b(\widehat W) \to \operatorname{Tw}(\operatorname{Moore}(Q))$ to twisted complexes over the dg-category of Moore path chains on $Q$.

## Depends on

- [Abbondandolo–Schwarz isomorphism between wrapped Floer and loop-space homology](abbondandolo-schwarz-isomorphism-for-cotangent-fibers.md)
- [$A_\infty$-functors and quasi-equivalences](../a-infinity-structures-and-homological-perturbation/a-infinity-functors-and-quasi-equivalences.md)
- [Twisted complexes over an $A_\infty$-category](../a-infinity-structures-and-homological-perturbation/a-infinity-twisted-complexes.md)

## Proof depends on

- [Abbondandolo–Schwarz isomorphism between wrapped Floer and loop-space homology](abbondandolo-schwarz-isomorphism-for-cotangent-fibers.md)
- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](../exact-and-wrapped-fukaya-categories/wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Testing bijectivity after composing with a bijection](../../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijectivity-after-postcomposition-with-a-bijection.md)
- [Quasi-isomorphisms of complexes — definition](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)

## Expansion

- Normalized cubical chains on Moore path spaces and strictly associative concatenation
- Moduli spaces $\mathcal H_{d+1}$ of perturbed disks with one boundary arc on $Q$ and $d$ arcs on wrapped Lagrangians
- Boundary evaluation on $Q$ and compatible chains in $\operatorname{Moore}(Q)$
- The right-inverse identity for $H^*(\mathcal F^1)$ with the Abbondandolo–Schwarz comparison from loop homology to wrapped Floer cohomology
- Orientation signs for $w_2(Q)$ (Abouzaid 2012, Appendix A)

## Sources

- M. Abouzaid, *On the wrapped Fukaya category and based loops*, J. Symplectic Geom. 10 (2012), 27–79, Theorem 1.1 and Corollary 1.2, [doi:10.4310/jsg.2012.v10.n1.a3](https://doi.org/10.4310/jsg.2012.v10.n1.a3).
