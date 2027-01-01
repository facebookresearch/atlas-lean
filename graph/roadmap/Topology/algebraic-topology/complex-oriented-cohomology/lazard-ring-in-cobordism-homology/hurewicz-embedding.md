# Hurewicz embedding of the Lazard ring

Let $\theta:L\to\pi_*(MU)$ classify the formal group law of the canonical complex orientation of $MU$, where $L$ is the Lazard ring in homological grading. Let $h$ be the integral Hurewicz map induced by the unit of the Eilenberg–MacLane spectrum $H\mathbb Z$. Identify $H_*(MU;\mathbb Z)$ with $B=\mathbb Z[b_1,b_2,\ldots]$ using the [homology generators](../homology-and-orientations-of-complex-cobordism/generalized-homology-of-complex-cobordism.md) $b_i=b_i^{H\mathbb Z}$ of degree $2i$ for $i\geq 1$.

The composite

$$
L\xrightarrow{\theta}\pi_*(MU)\xrightarrow{h}H_*(MU;\mathbb Z)=B
$$

is the [classifying map in additive coordinates](lazard-indecomposables.md) $\varphi$: it classifies $g(g^{-1}(X)+g^{-1}(Y))$, where $g(T)=T+\sum_{i\geq 1}b_iT^{i+1}$ and $g^{-1}$ is its compositional inverse. This composite is injective and becomes an isomorphism after tensoring over $\mathbb Z$ with $\mathbb Q$.

## Depends on

- [Lazard ring](../lazard-ring.md)
- [Lazard indecomposables in additive coordinates](lazard-indecomposables.md), for $\varphi$.
- [Complex cobordism](../complex-cobordism.md)
- [Complex orientation](../complex-orientation.md)
- [Formal group law of a complex orientation](../orientation-formal-group-law.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Eilenberg–MacLane spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [Generalized homology of complex cobordism](../homology-and-orientations-of-complex-cobordism/generalized-homology-of-complex-cobordism.md)

## Proof depends on

- [Comparison of complex cobordism orientations](../homology-and-orientations-of-complex-cobordism/comparison-of-complex-cobordism-orientations.md)
- [Complex cobordism formal group law under coordinate change](../homology-and-orientations-of-complex-cobordism/complex-cobordism-formal-group-law-under-coordinate-change.md)
- [Homomorphisms from the Lazard ring are determined by the mixed coefficients](../universal-formal-group-laws/hom-ext.md)
- [Lazard indecomposables in additive coordinates](lazard-indecomposables.md)
- [Lifting generators of the Lazard indecomposables](lifting-lazard-generators.md)

## Sources

- Jacob Lurie, *Chromatic Homotopy Theory*, Harvard Math 252x, [Lecture 7, *The Homology of MU*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture7.pdf), February 9, 2010, pp. 1–3, Proposition 2, Corollary 3, Claim 4, Proposition 5 and Corollaries 6–7.
- Jacob Lurie, *Chromatic Homotopy Theory*, Harvard Math 252x, [Lecture 10, *The Proof of Quillen’s Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture10.pdf), February 19, 2010, p. 2, first sentence of the proof of Theorem 4, for integral injectivity.
