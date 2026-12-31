# Rational chromatic Ext and integral degree-zero primitives

Fix a prime $p$, including $p=2$. Write $B=BP_*$, $H=BP_*BP$ and $M^0=\mathbb Q\otimes_{\mathbb Z}B$ with the rationalized unit coaction. For a graded $H$-comodule $M$, put $\operatorname{Ext}^{s,t}(M)=\operatorname{Ext}^{s,t}_H(B,M)$ with cohomological degree $s$ and internal degree $t$. Negative cohomological degrees are zero by convention.

For all integers $s,t$,

$$
\operatorname{Ext}^{s,t}(M^0)\cong
\begin{cases}
\mathbb Q & (s,t)=(0,0),\\
0 & \text{otherwise}.
\end{cases}
$$

Integrally, the primitives in $B$ are exactly the $p$-local integer scalars. Thus for every integer $t$,

$$
\operatorname{Ext}^{0,t}(B)\cong
\begin{cases}
\mathbb Z_{(p)} & t=0,\\
0 & t\ne0.
\end{cases}
$$

The integral assertion concerns only the zero line, not higher cohomological degrees.

## Depends on

- [The Brown–Peterson spectrum](../../complex-oriented-cohomology/brown-peterson-spectrum.md): $B$ is a polynomial ring over the $p$-local integers.
- [Brown–Peterson cooperations](../../complex-oriented-cohomology/bp-cooperations.md): the primitives in $B$ equalize the two units of the flat Hopf algebroid.
- [The Adams–Novikov spectral sequence](../adams-novikov-spectral-sequence.md): the comodule Ext grading conventions.

## Proof depends on

- [Right derived Hom and Ext](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/ext-groups-and-their-computation-by-resolutions/right-derived-coyoneda-obj-add-equiv.md): extended comodules are acyclic for Hom from shifts of $B$, since the underlying graded $B$-module of the source is free.
- [Cobar resolution and complex](../../complex-oriented-cohomology/cobar-complex-comodule.md): use the unnormalized resolution with a full cooperation factor in each slot, before removing degeneracies.
- [Rational Brown–Peterson cooperations as a pair groupoid](rational-brownpeterson-cooperations-as-a-pair-groupoid.md): in degree $s\ge0$ the resulting rational cochains have $s+1$ tensor factors of $M^0$ over $\mathbb Q$.
- [Homotopic complex maps induce equal homology maps](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homotopies-and-cones-of-chain-maps/homotopic-complex-maps-induce-equal-homology-maps.md): the augmentation that kills positive-degree generators on the first tensor factor contracts the augmented complex.

## Related topics

- [Faithfully flat descent for algebras](../../../../RingTheory/modules/flatness-and-faithfully-flat-descent/bijective-tensor-product-equalizer-of-fa.md): the algebra equalizer is related to the degree-zero calculation. The full complex computes higher rational Ext here.

## Sources

The cobar calculation and the intersection with the integral coefficient ring are derived here. For the Ext groups:

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 5, Theorem 5.2.1, pp. 158–159 (not read; unverified).
