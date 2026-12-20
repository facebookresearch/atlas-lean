# Quillen's theorem on complex cobordism

The complex orientation of $MU$ gives a formal group law over $MU_*=\pi_*(MU)$, using the homological grading on its coefficients. By the universal property of the Lazard ring this law determines a graded ring homomorphism $L\to MU_*$. **Quillen's theorem** says that this particular map is an isomorphism.

Thus the tensor product law for the first Chern class of complex cobordism is the universal one. Combined with Lazard's polynomiality theorem, this identifies $MU_*$ with a polynomial ring over $\mathbb Z$ on one generator in each positive even degree. The coefficient map is canonical for the given orientation, even though the individual polynomial generators are not.

## Expansion

- Prove that $\pi_*(MU)=\mathbb{Z}[x_1,x_2,\ldots]$ with $x_i\in\pi_{2i}(MU)$, and that, modulo decomposables in $H_*(MU;\mathbb{Z})$, the Hurewicz image of $x_i$ is $-p\,b_i$ if $i=p^k-1$ for some prime $p$ and $-b_i$ otherwise (Ravenel, Theorem 3.1.5).
- Prove that the generators $x_i$ of the [Lazard ring](lazard-ring.md) $L$ can be chosen so that the image of $x_i$ in $QL\otimes\mathbb{Q}$ is $p\,m_i$ if $i=p^k-1$ for some prime $p$ and $m_i$ otherwise, where $m_i$ is the coefficient of $T^{i+1}$ in the logarithm of the universal law, and that $L$ is a subring of $\mathbb{Z}[m_1,m_2,\ldots]$ (Ravenel, Theorem A2.1.10(b) and (c)).

## Depends on

- [Complex cobordism](complex-cobordism.md)
- [Formal group law of a complex orientation](orientation-formal-group-law.md)
- [Lazard ring](lazard-ring.md)
- [Homotopy groups of a spectrum](../stable-homotopy-theory/stable-homotopy-groups.md)
- [Complex orientation](complex-orientation.md)
- [Chern classes in a complex oriented theory](chern-classes.md)

## Proof depends on

- [Generalized homology of complex cobordism](homology-and-orientations-of-complex-cobordism/generalized-homology-of-complex-cobordism.md)
- [Comparison of complex cobordism orientations](homology-and-orientations-of-complex-cobordism/comparison-of-complex-cobordism-orientations.md)
- [Complex cobordism formal group law under coordinate change](homology-and-orientations-of-complex-cobordism/complex-cobordism-formal-group-law-under-coordinate-change.md)
- [Graded Polynomiality](graded-polynomiality-of-the-lazard-ring/graded-polynomiality.md)
- [Strict isomorphisms of formal group laws](formal-group-isomorphisms.md), for comparing the two orientations in ordinary homology of $MU$.
- [Thom isomorphism for complex bundles](thom-isomorphism.md), for the homology calculation.

## Sources

- D. Quillen, [“On the formal group laws of unoriented and complex cobordism theory”](https://doi.org/10.1090/S0002-9904-1969-12401-8), *Bull. Amer. Math. Soc.* **75** (1969), 1293–1299.
- J. F. Adams, *Stable Homotopy and Generalised Homology*, Part II, Theorems 8.1 and 8.2.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), Theorem 4.1.6 and its proof.
