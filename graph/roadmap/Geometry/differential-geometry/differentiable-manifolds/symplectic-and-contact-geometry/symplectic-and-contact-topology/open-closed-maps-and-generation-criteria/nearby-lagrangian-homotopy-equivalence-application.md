# Homotopy equivalence of exact nearby Lagrangians in cotangent bundles

Every closed exact Lagrangian submanifold with vanishing Maslov class inside the cotangent bundle of a closed smooth manifold $Q$ is homotopy equivalent to $Q$ via the bundle projection, proved by combining cotangent-fiber generation of $\mathcal W(T^*Q)$ with Whitehead's theorem.

Let $Q$ be a closed connected smooth $n$-dimensional manifold ($n \ge 1$) and let $L \subset (T^*Q, \omega_{\mathrm{can}} = -d\lambda_{\mathrm{can}})$ be a closed connected exact Lagrangian submanifold whose Maslov class $\mu_L \in H^1(L; \mathbb Z)$ vanishes and which is relatively Pin for $b = \pi^* w_2(Q)$ (in particular, this holds automatically when $L$ and $Q$ are Spin; Kragh (2013) removed the Spin and vanishing-Maslov assumptions for homotopy equivalence, and Abouzaid–Kragh (2018) upgraded the conclusion to a simple homotopy equivalence).

Then the restriction of the cotangent bundle projection $\pi|_L : L \to Q$ is a **homotopy equivalence**. In particular, $\pi|_L$ induces an isomorphism on fundamental groups $\pi_1(L) \xrightarrow{\sim} \pi_1(Q)$ and on all homology groups with arbitrary local coefficients.

## Depends on

- [Cotangent-fiber split-generation of the wrapped Fukaya category $\mathcal W(T^*Q)$](abouzaid-cotangent-fiber-generation-of-wrapped-fukaya-category.md)
- [Exact, graded, and Spin Lagrangian branes](../exact-and-wrapped-fukaya-categories/exact-graded-and-spin-lagrangian-branes.md)
- [Lagrangian and exact Lagrangian graphs of one-forms](../linear-and-local-symplectic-geometry/exact-lagrangian-graphs-in-cotangent-bundles.md)

## Proof depends on

- [Cotangent-fiber split-generation of the wrapped Fukaya category $\mathcal W(T^*Q)$](abouzaid-cotangent-fiber-generation-of-wrapped-fukaya-category.md)
- [Exact, graded, and Spin Lagrangian branes](../exact-and-wrapped-fukaya-categories/exact-graded-and-spin-lagrangian-branes.md)
- [Homotopy equivalences of CW complexes are detected by the fundamental group and the homology of universal covers](../../../../../../Topology/algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-equivalences-detected-on-universal-covers.md), for the last step

## Expansion

An expansion of the nearby Lagrangian homotopy-equivalence theorem breaks into:

- **Ranking the fiber homology $\operatorname{rk} HF^*(T^*_q Q, L) = 1$:** proving from cotangent-fiber generation and Poincaré duality for $HF^*(L, L) \cong H^*(L)$ that the twisted complex over $C_{-*}(\Omega_q Q)$ associated to $L$ is invertible of rank $1$, giving a degree-$\pm 1$ map $\pi|_L : L \to Q$ (Fukaya–Seidel–Smith 2008; Abouzaid 2012 §2);
- **Isomorphism on $\pi_1$ via covering spaces:** lifting $L$ to the universal cover $\widetilde Q$ and using non-vanishing of Floer cohomology with local systems to rule out nontrivial kernel or finite-index image of $(\pi|_L)_* : \pi_1(L) \to \pi_1(Q)$;
- **Isomorphism on twisted homology:** proving that $\pi|_L$ induces an isomorphism $H_*(L; \mathbb Z[\pi_1(Q)]) \xrightarrow{\sim} H_*(Q; \mathbb Z[\pi_1(Q)])$.

With the isomorphisms on $\pi_1$ and on twisted homology, the linked criterion for CW complexes shows that $\pi|_L$ is a homotopy equivalence. It applies because closed smooth manifolds have CW structures; a further expansion links this fact.

## Sources

- M. Abouzaid, *Nearby Lagrangians with vanishing Maslov class are homotopy equivalent*, Invent. Math. 189 (2012), 251–313, Theorem 1.1, [doi:10.1007/s00222-011-0365-0](https://doi.org/10.1007/s00222-011-0365-0).
- K. Fukaya, P. Seidel, and I. Smith, *Exact Lagrangian submanifolds in simply-connected cotangent bundles*, Invent. Math. 172 (2008), 1–27, Theorem 1.1, [doi:10.1007/s00222-007-0092-8](https://doi.org/10.1007/s00222-007-0092-8).
- T. Kragh, *Parametrized ring-spectra and the nearby Lagrangian conjecture*, Geom. Topol. 17 (2013), 639–731, Theorem 1.1, [doi:10.2140/gt.2013.17.639](https://doi.org/10.2140/gt.2013.17.639).
- M. Abouzaid and T. Kragh, *Simple homotopy equivalence of nearby Lagrangians*, Acta Math. 220 (2018), 207–237, Theorem 1.1, [doi:10.4310/acta.2018.v220.n2.a1](https://doi.org/10.4310/acta.2018.v220.n2.a1).
