# Yau's theorem (the Calabi conjecture)

On a compact Kähler manifold, every closed real $(1, 1)$-form representing $2\pi c_1(M)$ is the Ricci form of exactly one Kähler metric in a prescribed Kähler class; in particular, if $c_1(M) = 0$ in real cohomology, every Kähler class contains exactly one Ricci-flat Kähler metric.

Let $M$ be a compact connected complex manifold of complex dimension $n \ge 1$, let $\omega$ be a Kähler form on $M$, with Ricci form $\rho_\omega$, and let $c_1(M) \in H^2_{\mathrm{dR}}(M; \mathbb{R})$ be the first Chern class of $M$, so that $[\rho_\omega] = 2\pi c_1(M)$. A Kähler form $\omega'$ is **in the class** $[\omega]$ if $[\omega'] = [\omega]$ in $H^2_{\mathrm{dR}}(M; \mathbb{R})$.

**Theorem (Calabi conjecture; Yau, uniqueness by Calabi).** For every smooth closed real $(1, 1)$-form $\rho'$ on $M$ with $[\rho'] = 2\pi c_1(M)$ there is exactly one Kähler form $\omega'$ in the class $[\omega]$ whose Ricci form is $\rho'$.

**Equivalent Monge–Ampère form.** For every smooth function $F : M \to \mathbb{R}$ with $\int_M e^F \omega^n = \int_M \omega^n$, there is a smooth function $\varphi : M \to \mathbb{R}$ with $\omega + i \partial \bar\partial \varphi > 0$ (a Kähler form) and

$$(\omega + i \partial \bar\partial \varphi)^n = e^F \omega^n,$$

and $\varphi$ is unique up to an additive constant (unique if one also requires $\int_M \varphi \, \omega^n = 0$). The two forms correspond through $\omega' = \omega + i \partial \bar\partial \varphi$ and $\rho' = \rho_\omega - i \partial \bar\partial F$; by the $\partial \bar\partial$-lemma every $\rho'$ as in the theorem has this form for some $F$, unique up to a constant that the normalisation of $\int_M e^F \omega^n$ fixes.

**Ricci-flat metrics.** If $c_1(M) = 0$ in $H^2_{\mathrm{dR}}(M; \mathbb{R})$, then taking $\rho' = 0$ shows that every Kähler class on $M$ contains exactly one Ricci-flat Kähler form. In particular every compact Calabi–Yau manifold carries Ricci-flat Kähler metrics, exactly one in each Kähler class.

## Depends on

- [Kähler Ricci form and the first Chern class](kahler-manifold-and-ricci-form.md)
- [Hermitian and Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Compact Calabi–Yau manifolds](calabi-yau-manifold.md)

## Proof depends on

- [Kähler Ricci form and the first Chern class](kahler-manifold-and-ricci-form.md)
- [Hermitian and Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Compact Calabi–Yau manifolds](calabi-yau-manifold.md)
- [Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/frolicher-degeneration-and-ddbar-lemma.md)

## Expansion

This node is to be broken down. A complete expansion needs the following prerequisites, each as its own page.

1. **Reduction to Monge–Ampère.** The $\partial \bar\partial$-lemma for real exact $(1, 1)$-forms on compact Kähler manifolds, and the local formula $\rho = -i \partial \bar\partial \log \det(h_{j\bar k})$, which together turn the prescription of the Ricci form into the complex Monge–Ampère equation above.
2. **Uniqueness (Calabi).** If $\omega + i \partial \bar\partial \varphi_1$ and $\omega + i \partial \bar\partial \varphi_2$ have the same volume form, then $\varphi_1 - \varphi_2$ is constant, by integrating $(\varphi_1 - \varphi_2)$ against the difference of the two top-degree forms and using positivity.
3. **Analytic background.** Hölder spaces $C^{k, \alpha}(M)$ on a compact Riemannian manifold, Schauder estimates and Fredholm theory for linear elliptic operators such as the Laplacian of a Kähler metric, and the inverse function theorem in Banach spaces.
4. **Continuity method.** For $t \in [0, 1]$, solve $(\omega + i \partial \bar\partial \varphi_t)^n = c_t e^{t F} \omega^n$; openness of the set of solvable $t$ follows from the invertibility of the linearised operator (a Laplacian) on functions of mean zero.
5. **A priori estimates (Yau).** The $C^0$ estimate for $\varphi_t$ (Moser iteration), the second-order estimate bounding $\Delta_\omega \varphi_t$ (the Aubin–Yau inequality), and the third-order estimate of Calabi or the Evans–Krylov $C^{2, \alpha}$ estimate; with Schauder bootstrapping they give closedness of the solvable set and smoothness of the solution.
6. **Holonomy of the Ricci-flat metrics.** For a Kähler metric $g$ on a compact connected complex manifold $M$ of dimension $n$, $\operatorname{Hol}_p(g) \subseteq \operatorname{SU}(n)$ if and only if $g$ is Ricci-flat and $K_M \cong \mathcal{O}_M$; so the Ricci-flat metrics produced on a compact Calabi–Yau manifold have holonomy in $\operatorname{SU}(n)$, and their holomorphic volume form can be chosen parallel. This needs, each on its own page: the holonomy principle (parallel tensor fields correspond to $\operatorname{Hol}_p(g)$-invariant tensors at $p$), the identification of the Ricci form with $i$ times the curvature of the connection induced on the anticanonical bundle $K_M^{-1}$, and Bochner's argument that on a compact Ricci-flat Kähler manifold every holomorphic $(n, 0)$-form is parallel (Joyce, Chapter 6; Besse, Chapter 10).

## Sources

- S.-T. Yau, "On the Ricci curvature of a compact Kähler manifold and the complex Monge–Ampère equation. I", *Communications on Pure and Applied Mathematics* 31 (1978), 339–411.
- E. Calabi, "On Kähler manifolds with vanishing canonical class", in *Algebraic Geometry and Topology: A Symposium in Honor of S. Lefschetz*, Princeton University Press, 1957, 78–89.
- D. D. Joyce, *Compact Manifolds with Special Holonomy*, Oxford Mathematical Monographs, Oxford University Press, 2000, Chapter 5 (the Calabi conjecture and its proof).
- A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 10, Springer, 1987, Chapter 11 (Kähler–Einstein metrics and the Calabi conjecture).
