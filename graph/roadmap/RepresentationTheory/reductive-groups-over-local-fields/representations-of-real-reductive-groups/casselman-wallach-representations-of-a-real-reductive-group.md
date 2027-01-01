# Casselman–Wallach representations of a real reductive group

Let $G$ be a [real reductive group](schwartz-functions-on-a-real-reductive-group.md), with a maximal compact subgroup $K$, and let $\mathrm{Z}(\mathfrak{g}_{\mathbb{C}})$ be the centre of the [universal enveloping algebra](../../../Algebra/nonassociative-algebras/universal-enveloping-algebra.md) $\mathrm{U}(\mathfrak{g}_{\mathbb{C}})$.

- A **representation** of $G$ is a continuous linear action of $G$ on a complete, Hausdorff, [locally convex](../../../Topology/topological-modules/local-convexity-via-convex-neighbourhoods/a-convex-neighbourhood-basis-at-every-point.md) complex topological vector space $V$.
- For $v \in V$ let $c_v(g) = gv$. The vectors $v$ with $c_v$ smooth form a $G$-stable subspace, the **smoothing** of $V$, topologized as a subspace of the space of smooth $V$-valued functions on $G$ through $v \mapsto c_v$. The representation is **smooth** if it equals its smoothing, that is, if the action map $G \times V \to V$ is smooth; then $\mathrm{U}(\mathfrak{g}_{\mathbb{C}})$ acts on $V$ by $Xv = (X c_v)(1)$.
- $V$ is **$\mathrm{Z}(\mathfrak{g}_{\mathbb{C}})$-finite** if an ideal of finite codimension in $\mathrm{Z}(\mathfrak{g}_{\mathbb{C}})$ annihilates its smoothing, and **admissible** if each irreducible representation of $K$ has finite multiplicity in $V$. A representation that is both is a **Harish-Chandra representation**.
- $V$ has **moderate growth** if each continuous seminorm $\lvert \cdot \rvert_{\mu}$ of $V$ admits a positive function $\phi$ on $G$ that has [moderate growth](schwartz-functions-on-a-real-reductive-group.md), and a second continuous seminorm $\lvert \cdot \rvert_{\nu}$ of $V$, such that $\lvert gv \rvert_{\mu} \le \phi(g) \lvert v \rvert_{\nu}$ for all $g \in G$ and $v \in V$.
- A **Casselman–Wallach representation** of $G$ is a representation on a Fréchet space that is smooth, of moderate growth and Harish-Chandra.
- Two Casselman–Wallach representations $U^{\infty}$ and $V^{\infty}$ are **contragredient to each other** when they come with a $G$-invariant, nondegenerate, continuous bilinear map $\langle \cdot, \cdot \rangle : U^{\infty} \times V^{\infty} \to \mathbb{C}$. The strong duals of $V^{\infty}$ and of $U^{\infty}$ are then written $U^{-\infty}$ and $V^{-\infty}$.
- A linear map $\lambda : E \to F$ of topological vector spaces is a **topological homomorphism** if the linear bijection from $E / \ker \lambda$, with the quotient topology, onto the image of $\lambda$, with the subspace topology of $F$, is a homeomorphism.

## Depends on

- [Schwartz functions and densities on a real reductive group](schwartz-functions-on-a-real-reductive-group.md)
- [Universal enveloping algebra of a Lie algebra](../../../Algebra/nonassociative-algebras/universal-enveloping-algebra.md)
- [A convex neighbourhood basis at every point](../../../Topology/topological-modules/local-convexity-via-convex-neighbourhoods/a-convex-neighbourhood-basis-at-every-point.md)

## Sources

- B. Sun and C.-B. Zhu, *A general form of Gelfand–Kazhdan criterion*, Manuscripta Mathematica 136 (2011), 185–197, doi:[10.1007/s00229-011-0437-x](https://doi.org/10.1007/s00229-011-0437-x) (not read; unverified); read in arXiv:0903.1409v6: §1, representations, smoothing, $\mathrm{Z}(\mathfrak{g}_{\mathbb{C}})$-finite, admissible and Harish-Chandra representations, moderate growth and Casselman–Wallach representations, pp. 2–3, and topological homomorphisms, p. 4; §2, contragredient pairs and the strong duals, p. 4. <https://arxiv.org/abs/0903.1409v6>
