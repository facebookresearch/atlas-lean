# Equivalence with the zero section and cohomology isomorphism

Let $N$ be a [closed](../../../../../../Topology/manifolds-geometric-topology/closed-topological-manifold.md) oriented manifold, let $\pi : T^*N \to N$ be the cotangent bundle projection, and let $Q \subset T^*N$ be a closed exact [Lagrangian submanifold](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md) of the cotangent bundle with its [canonical symplectic structure](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md), with vanishing [Maslov class](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md). Then $Q$ is equivalent, in the [wrapped Fukaya category](../exact-and-wrapped-fukaya-categories/wrapped-fukaya-category-of-a-liouville-manifold.md) $\mathcal W_b(T^*N)$ over the integers twisted by $b = \pi^*w_2(N) \in H^2(T^*N;\mathbb F_2)$, the pullback of the second Stiefel–Whitney class of $N$, to the zero section equipped with some local system of rank one. Moreover, the inclusion $Q \hookrightarrow T^*N$ induces an isomorphism on cohomology.
## Depends on

- [Closed manifold, not required to be connected](../../../../../../Topology/manifolds-geometric-topology/closed-topological-manifold.md)
- [Lagrangian submanifolds and graphs of symplectomorphisms](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Canonical symplectic structure on a cotangent bundle](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Lagrangian Grassmannian and the Maslov index](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md)
- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](../exact-and-wrapped-fukaya-categories/wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Exact, graded, and Spin Lagrangian branes](../exact-and-wrapped-fukaya-categories/exact-graded-and-spin-lagrangian-branes.md)
- [Lagrangian and exact Lagrangian graphs of one-forms](../linear-and-local-symplectic-geometry/exact-lagrangian-graphs-in-cotangent-bundles.md)

## Proof depends on

- Rank-one local systems and equivalence in the twisted wrapped Fukaya category, as used in Appendix C.
- [Cotangent-fiber split-generation of the wrapped Fukaya category $\mathcal W(T^*Q)$](abouzaid-cotangent-fiber-generation-of-wrapped-fukaya-category.md)
- [Exact, graded, and Spin Lagrangian branes](../exact-and-wrapped-fukaya-categories/exact-graded-and-spin-lagrangian-branes.md)
- The Appendix C proof of Lemma C.1, including the finite covering trick cited there from Fukaya–Seidel–Smith, Section 5.1 and Corollary 1.3.
- The cohomology argument over $\mathbb F_2$, compatibility with Steenrod squares, and the Wu formula cited as Milnor–Stasheff, Lemma 11.13, in Appendix C's final paragraph.

## Expansion

- Expand the complete proof of Lemma C.1 in Appendix C of arXiv copy 1005.0358, including both the equivalence with the zero section equipped with a rank-one local system and the cohomology isomorphism.
- Expand the finite covering argument referenced in Appendix C's opening paragraph, and the passage from cotangent-fiber split-generation to the rank-one local system.
- Expand the removal of the relatively spin assumption in Appendix C's final paragraph: first obtain the $\mathbb F_2$-cohomology isomorphism for $\pi|_Q : Q \to N$, then use compatibility with Steenrod squares and the Wu formula to obtain $(\pi|_Q)^*w_2(N) = w_2(Q)$.

## Sources

- M. Abouzaid, *Nearby Lagrangians with vanishing Maslov class are homotopy equivalent*, Invent. Math. 189 (2012), 251–313, [doi:10.1007/s00222-011-0365-0](https://doi.org/10.1007/s00222-011-0365-0).
- Locators (numbering of arXiv copy 1005.0358): Appendix C, “Equivalence with the zero section,” opening paragraph, Lemma C.1, the setting of its proof, and the final paragraph.
