# Degreewise duality of the Steenrod bar and cobar calculations

Fix a prime $p$ and put $k=\mathbb F_p$. Use $k$ coefficients and tensor
products over $k$. Write $A=\mathcal A_p$ for the Steenrod algebra,
$\bar A$ for its augmentation ideal and $C=\mathcal A_*$ for the dual with
$C_i=\operatorname{Hom}_k(A^i,k)$. Let $Y$ be a bounded-below spectrum
with finite-dimensional cohomology in each degree. Write $M=H^*(Y)$ as a
graded left $A$-module and $V=H_*(Y)$ as a graded left $C$-comodule with
coaction dual to the action on $M$. Both categories use degree-zero
morphisms.

The sphere spectrum $\mathbb S$ has cohomology and homology $k$ in degree
zero. Write $\Sigma^t k$ for $k$ placed in degree $t$, with augmentation
action on the module side and coaction $x\mapsto 1\otimes x$ on the
comodule side.

The normalized free bar resolution of $M$ has terms
$P_s=A\otimes\bar A^{\otimes s}\otimes M$ for $s\ge 0$, with
$\bar A^{\otimes 0}=k$. The augmentation $P_0\to M$ is the action.
The boundary from $P_{s+1}$ multiplies adjacent algebra factors with
signs $(-1)^i$ for $0\le i\le s$, numbering the leading factor zero,
and acts on $M$ by the last factor with sign $(-1)^{s+1}$.

For every integer $t$, evaluation on tensors with leading factor $1$ and
degreewise duality give a natural isomorphism of cochain complexes

$$
\operatorname{Hom}_A(P_\bullet,\Sigma^t k)
\cong B_t^\bullet,\qquad
B_t^s=(\bar C^{\otimes s}\otimes V)_t,
$$

where $\bar C$ is the counit kernel and $B_t^\bullet$ has the
[normalized cobar differential](normalization-with-the-terminal-steenrod-coaction.md).
The Hom differential is precomposition with the boundary. In fixed
internal degree $t$ the tensor decomposition runs over
$i_1+\cdots+i_s+j=t$ with each $i_r>0$ and $M^j\ne 0$. This is a finite
sum of finite-dimensional spaces. Evaluation pairs each dual factor with
its corresponding input, with sign $(-1)^{ab}$ for each interchange of
homogeneous factors of degrees $a$ and $b$. The dual is taken separately
in each internal degree, not on the whole direct sum.

For a mod-$p$ Adams resolution of $Y$, write $E_2^{s,t}(\mathbb S,Y)$ for
the second page for maps out of the sphere. The comparison identifies
its two Ext descriptions, with the isomorphism between the Ext groups
natural in $Y$:

$$
E_2^{s,t}(\mathbb S,Y)\cong
\operatorname{Ext}_A^s(M,\Sigma^t k)\cong
\operatorname{Ext}_C^s(\Sigma^t k,V)
\qquad(s\ge 0,\ t\in\mathbb Z).
$$

## Depends on

- [The mod-p Steenrod algebra](steenrod-algebra.md)
- [Milnor dual Steenrod algebra](milnor-dual-steenrod-algebra.md)
- [Sphere spectrum](../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [Eilenberg–MacLane spectra](../spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [Ext by shifted morphisms](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/ext-by-shifted-morphisms/statement.md)
- [Mod-p Adams resolution of a spectrum](adams-resolution.md)
- [Exact couple of the mod-p Adams tower](adams-tower-exact-couple.md)
- [Normalization with the terminal Steenrod coaction](normalization-with-the-terminal-steenrod-coaction.md)

## Proof depends on

- [The first Adams page as a Hom complex over the Steenrod algebra](adams-first-page-complex.md)
- [Exactness of dual maps](../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/exact-dual-map-of-exact.md)
- [The Hom-cochain comparison with derived Ext](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/projective-linear-ext-and-derived-category-ext/linear-yoneda-homology-iso-ext.md)

## Expansion

Distinguish internal degree $t$ from resolution degree $s$. The comparison
requires finiteness in each internal degree and compatibility of the two
differentials, including the face that acts on the coefficient module.

## Sources

- The degreewise comparison is derived here. For the cobar complex and
  its cohomology, see D. C. Ravenel, *Complex Cobordism and Stable Homotopy
  Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004, Appendix 1,
  A1.2.11–A1.2.12 (not read; unverified).
