# Generalized homology of complex cobordism

Let $E$ be a [homotopy commutative ring spectrum](../../stable-homotopy-theory/homotopy-ring-spectra.md) with a [complex orientation](../complex-orientation.md) $x_E$, and let $MU$ be [complex cobordism](../complex-cobordism.md). Write $E_*(MU)=\pi_*(E\wedge MU)$, where $\pi_*$ denotes the [homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md). Let $\beta_j^E\in E_{2j}(\mathbb{CP}^\infty)$, for $j\geq 0$, be the homology classes dual to the [powers of the orientation](../complex-oriented-projective-space.md) $x_E^j$. For $i\geq 1$, let $b_i^E\in E_{2i}(MU)$ be the image of $\beta_{i+1}^E$ under the stable map $\mathbb{CP}^\infty\to\Sigma^2MU$ determined by the orientation of $MU$.

As a graded $\pi_*(E)$-algebra,

$$
E_*(MU)=\pi_*(E)[b_1^E,b_2^E,\ldots],
\qquad |b_i^E|=2i.
$$

## Expansion

- Prove that $H_*(MU;\mathbb{Z})=\mathbb{Z}[b_1,b_2,\ldots]$ with $b_i\in H_{2i}(MU)$ (Ravenel, Lemma 3.1.4(a)).

- Prove that $E_*(\mathbb{CP}^\infty)$ is a [free](../../../../LinearAlgebra/bases-and-dimension/free-module.md) $\pi_*(E)$-module on the classes $\beta_j^E$ (Ravenel, Section 4.1, before Lemma 4.1.7).

## Depends on

- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Complex orientation](../complex-orientation.md)
- [Finite projective space in a complex oriented theory](../complex-oriented-projective-space.md)
- [Complex cobordism](../complex-cobordism.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Formal group law of a complex orientation](../orientation-formal-group-law.md)
- [Atiyah–Hirzebruch spectral sequence](../../spectral-sequences/atiyah-hirzebruch-spectral-sequence.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Section 4.1, Lemma 4.1.7 and the preceding construction of $\beta_j^E$ and $b_i^E$, p. 107.
