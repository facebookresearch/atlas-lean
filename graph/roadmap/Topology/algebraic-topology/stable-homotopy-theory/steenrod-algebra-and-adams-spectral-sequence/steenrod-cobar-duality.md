# Cobar duality for Ext over the Steenrod algebra

Let $p$ be a prime, $k=\mathbb F_p$, $A=\mathcal A_p$ the Steenrod algebra
and $C=\mathcal A_*$ its degreewise dual. Use $k$ coefficients throughout.
Let $Y$ be a bounded-below spectrum with finite-dimensional cohomology in
each degree. Give $V=H_*(Y)$ the left $C$-coaction dual to the left
$A$-action on $H^*(Y)$. For the sphere spectrum $\mathbb S$, both
$H^*(\mathbb S)$ and $H_*(\mathbb S)$ are $k$ in degree zero, with the
augmentation action and the coaction $1\mapsto 1\otimes 1$, respectively.
Write $\Sigma^t k$ for $k$ placed in degree $t$.

Let $\bar C$ be the kernel of the counit of $C$. For each integer $t$, the
normalized cobar complex with sphere coefficients has terms

$$
B_t^s=(\bar C^{\otimes s}\otimes V)_t\qquad(s\ge 0),
$$

where the subscript denotes internal degree, all tensor products are over
$k$ and $\bar C^{\otimes 0}=k$. Write $\bar\Delta$ and $\bar\rho$ for the
coproduct and the coaction on $V$ projected onto $\bar C$ in each coalgebra
factor. The differential $B_t^s\to B_t^{s+1}$ is the sum of

- $(-1)^i$ times the insertion of $\bar\Delta$ in the $i$th coalgebra factor for $1\le i\le s$;
- $(-1)^{s+1}$ times the application of $\bar\rho$ to the last factor $V$.

For $s\ge 0$ the cohomology of this complex is

$$
H^s(B_t^\bullet)\cong \operatorname{Ext}^s_C(\Sigma^t k,V),
$$

where Ext is taken in graded left $C$-comodules with degree-zero morphisms.

## Depends on

- [The mod-p Steenrod algebra](steenrod-algebra.md)
- [Milnor dual Steenrod algebra](milnor-dual-steenrod-algebra.md)
- [Sphere spectrum](../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [Eilenberg–MacLane spectra](../spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [Ext by shifted morphisms](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/ext-by-shifted-morphisms/statement.md)

## Proof depends on

- [Exactness of dual maps](../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/exact-dual-map-of-exact.md)
- [The Hom-cochain comparison with derived Ext](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/projective-linear-ext-and-derived-category-ext/linear-yoneda-homology-iso-ext.md)
- [Ext from an injective resolution](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/ext-groups-and-their-computation-by-resolutions/homology-data-ext.md)

## Expansion

Locate a source for the degreewise duality comparison with the
[module Ext description of the second page](adams-first-page-complex.md)
for maps from $\mathbb S$:

$$
\operatorname{Ext}^s_A(H^*(Y),\Sigma^t k)
  \cong \operatorname{Ext}^s_C(\Sigma^t k,H_*(Y)).
$$

## Sources

- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004, Appendix 1, A1.2.11–A1.2.12, for the cobar complex and its cohomology.
