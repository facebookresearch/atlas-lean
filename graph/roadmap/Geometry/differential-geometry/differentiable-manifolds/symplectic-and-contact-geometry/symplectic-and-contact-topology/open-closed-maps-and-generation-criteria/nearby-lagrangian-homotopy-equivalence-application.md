# Homotopy equivalence of exact nearby Lagrangians in cotangent bundles

Every closed exact Lagrangian submanifold with vanishing Maslov class inside the cotangent bundle of a closed smooth manifold $Q$ is homotopy equivalent to $Q$ via the bundle projection, proved by combining cotangent-fiber generation of $\mathcal W(T^*Q)$ with Whitehead's theorem.

Let $Q$ be a closed connected smooth $n$-dimensional manifold ($n \ge 1$) and let $L \subset (T^*Q, \omega_{\mathrm{can}} = -d\lambda_{\mathrm{can}})$ be a closed connected exact Lagrangian submanifold whose Maslov class $\mu_L \in H^1(L; \mathbb Z)$ vanishes and which is relatively Pin for $b = \pi^* w_2(Q)$ (in particular, this holds automatically when $L$ and $Q$ are Spin; Kragh (2013) removed the Spin and vanishing-Maslov assumptions for homotopy equivalence, and Abouzaid–Kragh (2018) upgraded the conclusion to a simple homotopy equivalence).

Then the restriction of the cotangent bundle projection $\pi|_L : L \to Q$ is a **homotopy equivalence**. In particular, $\pi|_L$ induces an isomorphism on fundamental groups $\pi_1(L) \xrightarrow{\sim} \pi_1(Q)$ and on all homology groups with arbitrary local coefficients.

## Depends on

- [Closed manifold, not required to be connected](../../../../../../Topology/manifolds-geometric-topology/closed-topological-manifold.md)
- [Cotangent-fiber split-generation of the wrapped Fukaya category $\mathcal W(T^*Q)$](abouzaid-cotangent-fiber-generation-of-wrapped-fukaya-category.md)
- [Exact, graded, and Spin Lagrangian branes](../exact-and-wrapped-fukaya-categories/exact-graded-and-spin-lagrangian-branes.md)
- [Lagrangian and exact Lagrangian graphs of one-forms](../linear-and-local-symplectic-geometry/exact-lagrangian-graphs-in-cotangent-bundles.md)
- [Lagrangian submanifolds and graphs of symplectomorphisms](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Canonical symplectic structure on a cotangent bundle](../linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Lagrangian Grassmannian and the Maslov index](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md)

## Proof depends on

- [Abouzaid's fundamental-group isomorphism](abouzaid-fundamental-group-isomorphism.md)
- [Equivalence with the zero section and cohomology isomorphism](abouzaid-zero-section-equivalence-and-cohomology-isomorphism.md)
- [Cotangent-fiber split-generation of the wrapped Fukaya category $\mathcal W(T^*Q)$](abouzaid-cotangent-fiber-generation-of-wrapped-fukaya-category.md)
- [Exact, graded, and Spin Lagrangian branes](../exact-and-wrapped-fukaya-categories/exact-graded-and-spin-lagrangian-branes.md)
- [Hurewicz theorem for $(n-1)$-connected spaces, $n \ge 2$](../../../../../../Topology/algebraic-topology/homology-cohomology/hurewicz-theorem/hurewicz-theorem.md)
- [Weak homotopy equivalence](../../../../../../Topology/algebraic-topology/homotopy-theory/higher-homotopy-groups/weak-homotopy-equivalence.md)
- [Homotopy group $\pi_n(X, x_0)$, $n \ge 1$](../../../../../../Topology/algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group.md)
- [The orientation cover $\widetilde M \to M$ of a manifold](../../../../../../Topology/algebraic-topology/orientation-duality/orientation-cover/orientation-double-cover.md)
- [The orientation cover $\widetilde M \to M$ of a manifold is a two-sheeted covering space](../../../../../../Topology/algebraic-topology/orientation-duality/orientation-cover/orientation-double-cover-is-covering.md)
- [The orientation cover of a manifold is an orientable manifold](../../../../../../Topology/algebraic-topology/orientation-duality/orientation-cover/orientation-double-cover-orientable.md)
- Whitehead's theorem and the Whitehead and Hurewicz steps used for the oriented-base case in the Corollary's proof.
- The fundamental-group exact sequences and their commutative comparison diagram, and invariance of higher homotopy groups under passage to a cover, used in the Corollary's proof.
- Appendix C's removal of the relatively spin assumption using $\mathbb F_2$ cohomology, compatibility with Steenrod squares, and the Wu formula cited as Milnor–Stasheff, Lemma 11.13.

## Expansion

Follow the Corollary immediately after Theorem 1.1 in Section 1 of arXiv copy 1005.0358. In this page's notation, $Q$ is the base and $L$ is the Lagrangian; apply the adjacent source results with their base $N$ equal to $Q$ and their Lagrangian $Q$ equal to $L$.

- **Fundamental groups:** use [Abouzaid's fundamental-group isomorphism](abouzaid-fundamental-group-isomorphism.md) (Theorem 1.1) for the isomorphism induced by the inclusion $L \hookrightarrow T^*Q$.
- **Oriented bases:** use [Equivalence with the zero section and cohomology isomorphism](abouzaid-zero-section-equivalence-and-cohomology-isomorphism.md) (Lemma C.1) for its zero-section equivalence and cohomology conclusion, followed by the Whitehead and Hurewicz steps named in the Corollary's proof.
- **Removing the relatively spin assumption:** expand the argument in Appendix C's final paragraph, first obtaining the $\mathbb F_2$-cohomology isomorphism for $\pi|_L : L \to Q$ and then using compatibility with Steenrod squares and the Wu formula to obtain $(\pi|_L)^*w_2(Q) = w_2(L)$.
- **Nonorientable bases:** pass to the orientation cover $\widetilde Q \to Q$ and let $\widetilde L$ be the inverse image of $L$ in $T^*\widetilde Q$. Apply the oriented-base case to $\widetilde L \hookrightarrow T^*\widetilde Q$. Expand the source's connectedness and surjectivity step for the cover, the displayed fundamental-group exact sequences and their comparison diagram, and the use of invariance of higher homotopy groups under covering. Complete the Whitehead step described in the Corollary's proof.

Open steps:

- Theorem 1.1's proof in Sections 2–6 and its prerequisites.
- Lemma C.1's complete Appendix C proof, including its finite covering argument and the passage from cotangent-fiber split-generation to a rank-one local system.
- Whitehead's theorem, and the precise applicability of Whitehead and Hurewicz in the Corollary's oriented-base argument.
- Invariance of higher homotopy groups under passage to a cover.
- The connectedness and surjectivity step, the fundamental-group exact sequences for the covers, and the comparison of those sequences.
- The cited Wu formula (Milnor–Stasheff, Lemma 11.13) and compatibility with Steenrod squares used to remove the relatively spin assumption.
- The relation between the source's conclusion for the inclusion and this page's conclusion for the bundle projection.

Locators (numbering of arXiv copy 1005.0358): Section 1, Theorem 1.1, the following Corollary and its proof; Appendix C, Lemma C.1, its opening paragraph and proof setting, and its final paragraph.

## Sources

- M. Abouzaid, *Nearby Lagrangians with vanishing Maslov class are homotopy equivalent*, Invent. Math. 189 (2012), 251–313, Theorem 1.1, [doi:10.1007/s00222-011-0365-0](https://doi.org/10.1007/s00222-011-0365-0).
- K. Fukaya, P. Seidel, and I. Smith, *Exact Lagrangian submanifolds in simply-connected cotangent bundles*, Invent. Math. 172 (2008), 1–27, Theorem 1.1, [doi:10.1007/s00222-007-0092-8](https://doi.org/10.1007/s00222-007-0092-8).
- T. Kragh, *Parametrized ring-spectra and the nearby Lagrangian conjecture*, Geom. Topol. 17 (2013), 639–731, Theorem 1.1, [doi:10.2140/gt.2013.17.639](https://doi.org/10.2140/gt.2013.17.639).
- M. Abouzaid and T. Kragh, *Simple homotopy equivalence of nearby Lagrangians*, Acta Math. 220 (2018), 207–237, Theorem 1.1, [doi:10.4310/acta.2018.v220.n2.a1](https://doi.org/10.4310/acta.2018.v220.n2.a1).
