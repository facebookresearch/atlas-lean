# Triangulated structure on the stable homotopy category

Let $\mathrm{Sp}$ be the stable infinity-category of spectra, and let $h\mathrm{Sp}$ be its homotopy category. Its objects are spectra, and its morphisms from $X$ to $Y$ are the homotopy classes $[X,Y]=\pi_0\operatorname{Map}_{\mathrm{Sp}}(X,Y)$. Write $0$ for a zero object and $\Sigma X$ for the suspension $0\amalg_X0$ computed in $\mathrm{Sp}$.

The category $h\mathrm{Sp}$ is additive and is triangulated with translation $\Sigma$, whose inverse is the loop functor $\Omega$. A triangle

$$
X\xrightarrow{f}Y\xrightarrow{g}Z\xrightarrow{\partial}\Sigma X
$$

is distinguished exactly when it is isomorphic to one obtained by forming the cofiber of a representative of $f$ in $\mathrm{Sp}$ and taking the connecting map induced by $Y\to0$. The pushout square defining the cofiber is also a pullback, so the same square exhibits $X$ as the fiber of $Y\to Z$.

These triangles satisfy Verdier's four axioms: every morphism extends to a distinguished triangle, distinguished triangles are closed under isomorphism, and $X\xrightarrow{\mathrm{id}_X}X\to0\to\Sigma X$ is distinguished (TR1); a triangle is distinguished if and only if its rotation with last map $-\Sigma f$ is distinguished (TR2); a commutative square on the first two objects of distinguished triangles extends to a morphism of triangles (TR3); and distinguished triangles for two composable morphisms and their composite fit into a Verdier octahedron (TR4).

For every spectrum $W$, write $E_n(T)=[\Sigma^n W,T]$ and $E^n(T)=[T,\Sigma^n W]$ for every spectrum $T$ and integer $n$, where negative powers of $\Sigma$ use $\Omega$. Every distinguished triangle induces long exact sequences of abelian groups

$$
\cdots\longrightarrow E_n(X)\longrightarrow E_n(Y)\longrightarrow E_n(Z)\longrightarrow E_{n-1}(X)\longrightarrow\cdots
$$

and

$$
\cdots\longrightarrow E^n(Z)\longrightarrow E^n(Y)\longrightarrow E^n(X)\longrightarrow E^{n+1}(Z)\longrightarrow\cdots .
$$

The covariant boundary is postcomposition with $\partial$ followed by the identification $[\Sigma^n W,\Sigma X]\cong E_{n-1}(X)$. The contravariant boundary sends $a\colon X\to\Sigma^n W$ to $(\Sigma a)\circ\partial$. Taking $W$ to be the sphere spectrum $\mathbb S$ identifies $E_n(T)$ with the stable homotopy group $\pi_n(T)$.

## Proof sketch

Stability supplies the hypotheses of Lurie's theorem: $\mathrm{Sp}$ is pointed, admits cofibers, and has invertible suspension. Additivity comes from finite biproducts and the canonical abelian group law on homotopy classes. For TR1, form the iterated pushout defining the cofiber and its connecting map; the cofiber of an identity is zero. Closure under isomorphism is part of the definition. TR2 is the signed rotation lemma. For TR3, choose a homotopy witnessing commutativity of the given square, lifting it to a square of spectra. The universal properties of the two pushouts extend it to a map of cofiber diagrams and hence of triangles. TR4 is the octahedral cofiber lemma.

Applying $\operatorname{Map}_{\mathrm{Sp}}(U,-)$ to the cofiber square, viewed as a pullback, gives a fiber sequence of pointed mapping spaces for every spectrum $U$. Applying $\operatorname{Map}_{\mathrm{Sp}}(-,U)$ to that square, viewed as a pushout, does the same with the arrows reversed. On components, these give exactness at the middle term of each represented sequence. Applying the same observation to rotations and reindexing by suspension gives exactness at every term; replacing a map by its negative does not change its kernel or image.

## Depends on

- [The category of spectra](../spectra.md)
- [Stability of the infinity-category of spectra](stable-infinity-category-sp.md)
- [Distinguished triangles of spectra](distinguished-triangles-of-spectra.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)

## Proof depends on

- [Additivity of the homotopy category of spectra](additivity-homotopy-category-spectra.md)
- [Distinguished triangles of spectra](distinguished-triangles-of-spectra.md)
- [Rotation of distinguished triangles of spectra](rotation-of-distinguished-triangles.md)
- [Octahedral cofiber triangle for spectra](octahedral-cofiber-triangle.md)
- [Stability of the infinity-category of spectra](stable-infinity-category-sp.md)
- [Stable exactness and long exact sequences](../../../homotopical-algebra/model-category-development/stable-exactness.md)

## Remarks

The cited version of *Higher Algebra* is an unpublished manuscript.

## Sources

- J. Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definition 1.1.2.5 (pp. 22–23), Theorem 1.1.2.14 and Remark 1.1.2.15 (pp. 27–30). For represented exactness, see Notation 1.1.2.17 (p. 30), the long exact sequence preceding Definition 1.2.1.14 (p. 41), and the exact sequence in the proof of Proposition 1.2.1.16 (p. 42).
