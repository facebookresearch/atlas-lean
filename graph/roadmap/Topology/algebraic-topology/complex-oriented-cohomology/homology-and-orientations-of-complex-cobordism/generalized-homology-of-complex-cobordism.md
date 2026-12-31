# Generalized homology of complex cobordism

Let $E$ be a [homotopy commutative ring spectrum](../../stable-homotopy-theory/homotopy-ring-spectra.md) with a [complex orientation](../complex-orientation.md) $x_E$, and let $MU$ be [complex cobordism](../complex-cobordism.md). Write $E_*(MU)=\pi_*(E\wedge MU)$, where $\pi_*$ denotes the [homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md). Let $\beta_j^E\in E_{2j}(\mathbb{CP}^\infty)$, for $j\geq 0$, be the homology classes dual to the [powers of the orientation](../complex-oriented-projective-space.md) $x_E^j$. For $i\geq 1$, let $b_i^E\in E_{2i}(MU)$ be the image of $\beta_{i+1}^E$ under the stable map $\mathbb{CP}^\infty\to\Sigma^2MU$ determined by the orientation of $MU$.

As a graded $\pi_*(E)$-algebra,

$$
E_*(MU)=\pi_*(E)[b_1^E,b_2^E,\ldots],
\qquad |b_i^E|=2i.
$$

## Expansion

- A multiplicative Atiyah–Hirzebruch spectral sequence for the spectrum $MU$ with $E^2_{s,t}=H_s(MU;\mathbb Z)\otimes_{\mathbb Z}\pi_t(E)$ and an exhaustive skeletal filtration of the abutment $E_*(MU)$.
- A choice of integral polynomial generators $b_i$ for which $b_i\otimes 1$ in bidegree $(2i,0)$ is a permanent cycle with lift $b_i^E$ for every $i\geq 1$.

## Depends on

- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Complex orientation](../complex-orientation.md)
- [Finite projective space in a complex oriented theory](../complex-oriented-projective-space.md)
- [Generalized homology represented by a spectrum](../../stable-homotopy-theory/generalized-homology.md)
- [Finite-support coordinates in oriented homology of infinite projective space](finite-support-coordinates-in-oriented-homology-of-infinite-projective-space.md): the classes $\beta_j^E$ dual to the orientation powers.
- [Complex cobordism](../complex-cobordism.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Integral homology of complex cobordism](integral-homology-of-complex-cobordism.md): the polynomial algebra over $\mathbb Z$.
- [Finite-support coordinates in oriented homology of infinite projective space](finite-support-coordinates-in-oriented-homology-of-infinite-projective-space.md): freeness over $\pi_*(E)$ on the dual classes.
- [Formal group law of a complex orientation](../orientation-formal-group-law.md)
- [Atiyah–Hirzebruch spectral sequence](../../spectral-sequences/atiyah-hirzebruch-spectral-sequence.md): the skeletal filtration for finite CW complexes.

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Section 4.1, Lemma 4.1.7 and the preceding construction of $\beta_j^E$ and $b_i^E$, p. 107.
