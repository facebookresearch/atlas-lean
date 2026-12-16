# Integrating a differential form on parametrised cubes

A cube has an orientation even when its image has none. Let $Q^k=[0,1]^k$, with its coordinates in increasing order, and let $c:Q^k\to M$ extend smoothly to an open neighbourhood of the cube. Here $M$ is a finite-dimensional smooth real manifold without boundary. To measure a smooth real $k$-form $\omega$ on $c$, pull it back and integrate the coefficient of $dt_1\wedge\cdots\wedge dt_k$. Two extensions give the same coefficient: their derivatives agree in the interior and hence on its closure. This measures the parametrisation, not just its image. No injectivity, constant rank, orientation of $M$ or support condition on $\omega$ is needed.

For a square with parameters $(s,t)$ the signed sides are right minus left, minus top plus bottom. On each pair the free parameter **increases**; one changes the coefficient of an edge rather than reversing its map. This convention determines which faces cancel in higher dimensions.

## Expansion

- Define the free real vector space $C_k$ on smooth maps $c:Q^k\to M$ extending smoothly to a neighbourhood of $Q^k$, not on choices of extensions, with $k$-chains as finite sums (Sjamaar, 2017, §5.2).
- Define the face $c_{j,e}:[0,1]^{k-1}\to M$ for $k>0$ by inserting $e\in\{0,1\}$ in slot $j$ of $c$'s argument (Sjamaar, 2017, §5.2).
- Prove that precomposition of a smooth extension of $c$ with the affine inclusion inserting $e$ in slot $j$ gives a smooth extension of the face $c_{j,e}$ (not covered in Sjamaar, 2017, §5.2).
- Define the boundary $\partial c=\sum_{j=1}^k(-1)^{j-1}(c_{j,1}-c_{j,0})$ for $k\ge1$ and $\partial=0$ in degree zero, extended linearly to chains (Sjamaar, 2017, §5.2).
- Define $D_k$ as the span of $k$-cubes independent of some parameter, with $D_0=0$ (Sjamaar, 2017, §5.3).
- Define $N_k=C_k/D_k$ with induced boundary (not covered in Sjamaar, 2017, §5.3).
- Define a lift $z$ to represent a cycle exactly when $\partial z\in D_{k-1}$, taking $D_{-1}=0$ (Sjamaar, 2017, §5.3).
- Define a lift $z$ to represent a boundary exactly when $z=\partial b+a$ with $a\in D_k$ (Sjamaar, 2017, §5.3).
- Define $I$ on chains by linear extension from cubes, with $I(h)(x)=h(x)$ for a $0$-form $h$ on a point $x$ (Sjamaar, 2017, §5.1).
- Prove that $I(\omega)$ vanishes on $D_k$ for manifold cubes and hence induces a functional in the full linear dual of $N_k$ (not covered in Sjamaar, 2017, §5.3).
- Prove that for a smooth map $F:M\to P$, composition $c\mapsto F\circ c$ preserves faces (not covered in Sjamaar, 2017, §§5.1–5.4).
- Prove that for a smooth map $F:M\to P$, composition $c\mapsto F\circ c$ preserves degenerate cubes (not covered in Sjamaar, 2017, §§5.1–5.4).
- Prove that $I(F^*\eta)(c)=I(\eta)(F\circ c)$ for a form $\eta$ on $P$, including in degree zero (not covered in Sjamaar, 2017, §§5.1–5.4).
- For a $(k-1)$-form $\alpha$, $k\ge1$, write $c^*\alpha=\sum_j a_j\,dt_1\wedge\cdots\wedge\widehat{dt_j}\wedge\cdots\wedge dt_k$. In $c^*(d\alpha)=d(c^*\alpha)$ the top coefficient is $\sum_j(-1)^{j-1}\partial_j a_j$. Integrate first in direction $j$: the fundamental theorem of calculus gives exactly the two signed face integrals. In dual notation $I(d\alpha)=\delta I(\alpha)$, where $(\delta\phi)(b)=\phi(\partial b)$.
- Prove that Stokes' formula for chains holds for a manifold target (not covered in Sjamaar, 2017, §5.4).
- Define $(\delta\phi)(b)=\phi(\partial b)$ for a functional $\phi$ on chains (not covered in Sjamaar, 2017, §5.4).
- Define the pairing $H^k_{\rm dR}(M)\times H_k(N_\bullet)\to\mathbb R$ by sending the class of a closed $k$-form $\omega$ and the class of a normalised $k$-cycle $z$ to $I(\omega)(z)$ (not covered in Sjamaar, 2017, §§5.1–5.4).
- Prove that changing a closed form by $d\alpha$ does not change the pairing on a normalised cycle (not covered in Sjamaar, 2017, §§5.1–5.4).
- Prove that changing a normalised cycle by $\partial b$ does not change the pairing for a closed form $\omega$ (not covered in Sjamaar, 2017, §§5.1–5.4).

## Depends on

- [Smooth global forms](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/global-forms.md)
- [Exterior differentiation on global forms](../../../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/d.md)
- [The real de Rham complex](../../../../../AlgebraicGeometry/not-yet-classified/real-de-rham-singular-models/real-de-rham-complex.md)

## Proof depends on

- [The differential of a smooth map](../../tangent-spaces-and-point-derivations/differential-smooth-map.md)
- [Interchanging the order of integration](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [The boundary of a boundary is zero for cubical chains](boundary-boundary-zero-cubical-chains.md)
- [Degenerate cubical chains have vanishing integral and degenerate boundary](degenerate-cubical-chains-integral-and-boundary.md)
- [Stokes' theorem for cubical chains](stokes-theorem-cubical-chains.md)

## Sources

- Reyer Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), revised 2017, Thm. 3.11 (pullback and exterior differentiation), §§5.1–5.4, pp. 63–71 (Prop. 5.4, Lemmas 5.5 and 5.9, Thm. 5.11 and Cor. 5.12); §7.1, pp. 91–92. The face computation is on a Euclidean parameter domain; for a manifold target apply it to the pulled-back form.
- Tau Ceti Project, [*Differential geometry*, layer 8, §§8.3–8.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#layer-8-the-de-rham-theorem), for the neighbouring simplicial integration convention, not a cubical comparison theorem.
