# Integrating a differential form on parametrised cubes

A cube has an orientation even when its image has none. Let $Q^k=[0,1]^k$, with its coordinates in increasing order, and let $c:Q^k\to M$ extend smoothly to an open neighbourhood of the cube. Here $M$ is a finite-dimensional smooth real manifold without boundary. To measure a smooth real $k$-form $\omega$ on $c$, pull it back and integrate the coefficient of $dt_1\wedge\cdots\wedge dt_k$. Two extensions give the same coefficient: their derivatives agree in the interior and hence on its closure. This measures the parametrisation, not just its image. No injectivity, constant rank, orientation of $M$ or support condition on $\omega$ is needed.

For a square with parameters $(s,t)$ the signed sides are right minus left, minus top plus bottom. On each pair the free parameter **increases**; one changes the coefficient of an edge rather than reversing its map. This convention determines which faces cancel in higher dimensions.

## Expansion

- Form the free real vector space $C_k$ on such maps (not on choices of extensions). Its chains are finite sums. For $k>0$ let $c_{j,e}$ insert $e\in\{0,1\}$ in slot $j$ of $c$'s argument; precomposition with that affine inclusion gives a smooth extension of the face.
- Define $\partial c=\sum_{j=1}^k(-1)^{j-1}(c_{j,1}-c_{j,0})$ and set $\partial=0$ in degree zero. Fixing slots $i<j$ in either order gives the same parametrised face; after fixing $i$, slot $j$ has index $j-1$, so the two coefficients are opposite. Thus $\partial^2=0$.
- Let $D_k$ be spanned by cubes independent of some parameter, with $D_0=0$. The two faces in a missing direction coincide; all other faces still omit a parameter. Hence $N_k=C_k/D_k$ has a boundary. A lift $z$ represents a cycle exactly when $\partial z\in D_{k-1}$, and represents a boundary exactly when $z=\partial b+a$ with $a\in D_k$ (take $D_{-1}=0$).
- Define $I(\omega)(c)=\int_{Q^k}c^*\omega$, using $I(h)(x)=h(x)$ on a point and extending linearly to chains. On a cube omitting a parameter the differential kills that coordinate vector, so the alternating coefficient vanishes. Thus $I(\omega)$ belongs to the full linear dual of $N_k$.
- For a smooth $F:M\to P$, composition preserves faces and degenerate cubes; pullback composition gives $I(F^*\eta)(c)=I(\eta)(F\circ c)$, including in degree zero.
- For a $(k-1)$-form $\alpha$, $k\ge1$, write $c^*\alpha=\sum_j a_j\,dt_1\wedge\cdots\wedge\widehat{dt_j}\wedge\cdots\wedge dt_k$. In $c^*(d\alpha)=d(c^*\alpha)$ the top coefficient is $\sum_j(-1)^{j-1}\partial_j a_j$. Integrate first in direction $j$: the fundamental theorem of calculus gives exactly the two signed face integrals. In dual notation $I(d\alpha)=\delta I(\alpha)$, where $(\delta\phi)(b)=\phi(\partial b)$.
- Descend to a pairing $H^k_{\rm dR}(M)\times H_k(N_\bullet)\to\mathbb R$. Changing a form by $d\alpha$ costs $I(\alpha)(\partial z)=0$ on a normalised cycle. Changing the cycle by $\partial b$ costs $I(d\omega)(b)=0$ for a closed form. These are two different uses of Stokes. Neither identifies this cubical homology with ordinary singular homology.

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
