# Tensor product pullback of the complex cobordism orientation

Let $E$ be a homotopy commutative ring spectrum with complex orientation $x_E$.
Write $x_{MU}$ for the canonical orientation of complex cobordism $MU$.
Put $A=E\wedge MU$ and $R=\pi_*(A)$. Write $\widehat{x}_E$ and
$\widehat{x}_{MU}$ for the images of these classes under the maps
$E\to A$ and $MU\to A$ given by the unit of the other factor.
View the formal group law $F_E$ of $x_E$ over $R$ via the first map.
For the homology generators $b_i^E\in E_{2i}(MU)=R_{2i}$, set
$g_E(T)=T+\sum_{i\geq 1} b_i^E T^{i+1}$.

Let $P=\mathbb{CP}^\infty$, let $p_1,p_2:P\times P\to P$ be the projections,
and let $t:P\times P\to P$ classify the tensor product of the two universal
line bundles pulled back along them. In $A^2(P\times P)$ one has

$$
t^*\widehat{x}_{MU}
= g_E\bigl(F_E(p_1^*\widehat{x}_E,p_2^*\widehat{x}_E)\bigr).
$$

## Depends on

- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Complex orientation](../complex-orientation.md)
- [Complex cobordism](../complex-cobordism.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [The reduced cohomology theory of a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md)
- [Classifying complex vector bundles](../complex-vector-bundle-classification.md)
- [One-dimensional formal group laws](../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/formal-group-law.md)
- [Commutativity of a formal group law](../../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/commutative-formal-group-law.md)
- [Formal group law of a complex orientation](../orientation-formal-group-law.md)
- [Generalized homology of complex cobordism](generalized-homology-of-complex-cobordism.md)

## Proof depends on

- [Comparison of complex cobordism orientations](comparison-of-complex-cobordism-orientations.md)

## Sources

- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004 (printed edition not read; unverified). Read in the [author's PDF](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), whose page numbers are given here: §4.1, Definition 4.1.1 and Example 4.1.3 (pp. 104–105) for the orientations, Lemma 4.1.4(c) (p. 105) for $t$ and $F_E$, Lemmas 4.1.7–4.1.8 (pp. 106–107) for the coefficients and $g_E$, and the first three lines of the calculation in the proof of Corollary 4.1.9 (p. 107) for the pullback identity.
