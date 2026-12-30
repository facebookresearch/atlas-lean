# The first Adams page as a Hom complex over the Steenrod algebra

Let $p$ be a prime, $k=\mathbb F_p$, $A=\mathcal A_p$ the Steenrod algebra
and $H^*$ cohomology with coefficients in $k$. Let $Y$ be a bounded-below
spectrum with each $H^n(Y)$ finite-dimensional. Choose a mod-$p$ Adams
resolution of $Y$ with maps $g_s:Y_s\to K_s$ and
$\partial_s:K_s\to\Sigma Y_{s+1}$. Write $F_s=H^*(\Sigma^s K_s)$ for the terms
of its free resolution of $H^*(Y)$. The boundary $b_{s+1}:F_{s+1}\to F_s$ is
induced by

$$
\Sigma^s K_s\xrightarrow{\Sigma^s\partial_s}\Sigma^{s+1}Y_{s+1}
  \xrightarrow{\Sigma^{s+1}g_{s+1}}\Sigma^{s+1}K_{s+1}.
$$

Use degree-preserving maps of graded left $A$-modules. For the sphere
spectrum $\mathbb S$, the module $H^*(\Sigma^t\mathbb S)=\Sigma^t k$ is
concentrated in degree $t$, with $A$ acting by its augmentation.
For each integer $t$, the maps

$$
E_1^{s,t}(\mathbb S,Y)=[\Sigma^{t-s}\mathbb S,K_s]
  \xrightarrow{\ \cong\ }\operatorname{Hom}_A(F_s,\Sigma^t k),
\qquad f\longmapsto (\Sigma^s f)^*
$$

form an isomorphism of cochain complexes in $s\ge 0$: $d_1$ corresponds to
precomposition with $b_{s+1}$. On cohomology this gives

$$
E_2^{s,t}(\mathbb S,Y)\cong\operatorname{Ext}^s_A(H^*(Y),\Sigma^t k).
$$

## Depends on

- [Exact couple of the mod-p Adams tower](adams-tower-exact-couple.md)
- [Mod-p Adams resolution of a spectrum](adams-resolution.md)
- [Sphere spectrum](../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [The mod-p Steenrod algebra](steenrod-algebra.md)
- [Ext by shifted morphisms](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/ext-by-shifted-morphisms/statement.md)

## Proof depends on

- [Eilenberg–MacLane spectra](../spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [Serre–Cartan admissible basis of the Steenrod algebra](serre-cartan-admissible-basis.md)
- [The Hom-cochain comparison with derived Ext](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/projective-linear-ext-and-derived-category-ext/linear-yoneda-homology-iso-ext.md)

## Sources

- J. F. Adams, *On the structure and applications of the Steenrod algebra*, Commentarii Mathematici Helvetici **32** (1958), 180–214, Theorem 2.1, for the second page in the case of spaces.
- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, proof of Theorem 2.1.1(a).
