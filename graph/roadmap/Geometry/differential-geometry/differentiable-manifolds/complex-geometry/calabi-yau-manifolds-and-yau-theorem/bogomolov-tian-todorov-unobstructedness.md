# Bogomolov–Tian–Todorov unobstructedness theorem

The Kuranishi space of a compact Kähler manifold with holomorphically trivial canonical bundle is smooth: its deformations of complex structure are unobstructed, and the semi-universal deformation space is a smooth germ of dimension $h^1(X, T_X) = h^{n-1, 1}(X)$.

Let $X$ be a compact connected complex manifold of complex dimension $n \ge 1$ that admits a Kähler metric and has holomorphically trivial canonical bundle, $K_X = \Lambda^n T^{*1,0} X \cong \mathcal{O}_X$ (for example, a compact Calabi–Yau manifold). Let $T_X$ be the holomorphic tangent sheaf, with cohomology groups $H^q(X, T_X)$. By Kuranishi's theorem, $X$ has a **semi-universal (Kuranishi) deformation**: a proper flat holomorphic map of complex analytic spaces $\pi : \mathcal{X} \to (\operatorname{Def}(X), 0)$, over a germ of complex analytic space, with $\pi^{-1}(0) \cong X$, whose Kodaira–Spencer map $T_0 \operatorname{Def}(X) \to H^1(X, T_X)$ is an isomorphism, and which is semi-universal among deformations of $X$ over germs of complex spaces; the germ $\operatorname{Def}(X)$ is unique up to non-canonical isomorphism and is isomorphic to the zero set, in a neighbourhood of $0$ in $H^1(X, T_X)$, of a holomorphic obstruction map $\mathrm{ob} : (H^1(X, T_X), 0) \to (H^2(X, T_X), 0)$ vanishing to second order at $0$.

**Theorem.** Under these hypotheses $\operatorname{Def}(X)$ is smooth: it is isomorphic to the germ $(H^1(X, T_X), 0)$ of a complex vector space. Equivalently, $X$ admits a deformation over a smooth germ of dimension $h^1(X, T_X)$ whose Kodaira–Spencer map is an isomorphism. Moreover, contraction with a nowhere-vanishing holomorphic $n$-form gives an isomorphism of sheaves $T_X \cong \Omega^{n-1}_X$, so $\dim \operatorname{Def}(X) = h^1(X, T_X) = h^{n-1, 1}(X)$.

## Depends on

- [Compact Calabi–Yau manifolds](calabi-yau-manifold.md)
- [Hermitian and Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)

## Proof depends on

- [Compact Calabi–Yau manifolds](calabi-yau-manifold.md)
- [Hermitian and Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Hodge decomposition on compact Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/frolicher-degeneration-and-ddbar-lemma.md)

## Expansion

This node is to be broken down. A complete expansion needs the following prerequisites, each as its own page.

1. **Deformation theory of complex structures.** Families of compact complex manifolds, the Kodaira–Spencer map, and Kuranishi's theorem on the existence of a semi-universal deformation cut out by an obstruction map into $H^2(X, T_X)$.
2. **Maurer–Cartan description.** Nearby integrable complex structures correspond to forms $\phi \in \mathcal{A}^{0,1}(X, T^{1,0} X)$ with $\bar\partial \phi + \frac{1}{2} [\phi, \phi] = 0$, for the Frölicher–Nijenhuis bracket; the Kuranishi space is the space of small solutions modulo the gauge action.
3. **Tian–Todorov lemma.** With a nowhere-vanishing holomorphic $n$-form $\Omega$, contraction $\phi \mapsto \iota_\phi \Omega$ identifies $\mathcal{A}^{0,q}(X, T^{1,0} X)$ with $\mathcal{A}^{n-1, q}(X)$, and $\iota_{[\phi, \psi]} \Omega$ is $\partial$-exact (a Batalin–Vilkovisky-type identity) when $\iota_\phi \Omega$ and $\iota_\psi \Omega$ are $\partial$-closed.
4. **Hodge theory input.** The $\partial \bar\partial$-lemma, which makes the $\partial$-exact obstruction classes $\bar\partial$-exact, and harmonic representatives with Green's operator estimates in Hölder norms.
5. **Construction.** A power-series solution $\phi(t) = \sum_k \phi_k(t)$ of the Maurer–Cartan equation for every $t$ in a neighbourhood of $0$ in $\mathcal{H}^{0,1}(X, T^{1,0} X) \cong H^1(X, T_X)$, with convergence by Kuranishi's estimates; an algebraic alternative is the $T^1$-lifting criterion of Ran and Kawamata.

## Sources

- F. A. Bogomolov, "Hamiltonian Kählerian manifolds", *Doklady Akademii Nauk SSSR* 243 (1978), 1101–1104; English translation in *Soviet Mathematics Doklady* 19 (1978), 1462–1465 (the case of compact Kähler manifolds with a holomorphic symplectic form).
- G. Tian, "Smoothness of the universal deformation space of compact Calabi–Yau manifolds and its Petersson–Weil metric", in *Mathematical Aspects of String Theory* (S.-T. Yau, ed.), Advanced Series in Mathematical Physics 1, World Scientific, 1987, 629–646.
- A. N. Todorov, "The Weil–Petersson geometry of the moduli space of SU(n ≥ 3) (Calabi–Yau) manifolds. I", *Communications in Mathematical Physics* 126 (1989), 325–346.
- D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Chapter 6 (deformations of complex structures, the Maurer–Cartan equation and the Tian–Todorov theorem).
