# Fixed-nucleus two-electron Hamiltonian

Place the nucleus at the origin. For $\gamma>0$ and $\eta\ge0$ take the operator $H_\eta$ on the full spatial space $L^2(\mathbb R^6;\mathbb C)$ with domain $H^2(\mathbb R^6;\mathbb C)$ and action

$$
H_\eta\Psi=-\Delta_{x_1}\Psi-\Delta_{x_2}\Psi
-\frac{\gamma}{|x_1|}\Psi-\frac{\gamma}{|x_2|}\Psi
+\frac{\eta}{|x_1-x_2|}\Psi.
$$

Here $x_1,x_2\in\mathbb R^3$, each Laplacian sums three weak second derivatives and the multipliers are taken almost everywhere for Lebesgue measure. The Sobolev domain requires all weak derivatives through order two in $L^2$, componentwise. The notation $H_0$ here sets only the electron repulsion to zero.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Fourier realization of the negative Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Inverse-square Hardy bound in three dimensions](hardy-bound-in-three-dimensions.md): on three-dimensional slices, in either electron coordinate or in the relative coordinate.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): for squared slice norms with bounded truncations of the multiplier.
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): for removal of the truncations.
- [The zero-boundary Sobolev space on Euclidean space](../../../Analysis/function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/zero-boundary-sobolev-space-on-all-of-euclidean-space.md): with $p=2$ in dimension six, applied to the real and imaginary parts.
- [Orthogonal coordinate split for two Coulomb particles](../free-center-of-mass-and-coulomb-spectrum/orthogonal-coordinate-split-for-two-coulomb-particles.md): for the pair multiplier $1/(\sqrt{2}|y_2|)$ on the transformed $H^2$ domain.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=289), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §11.1, (11.6)–(11.8), p. 277; §11.2, the zero-interaction case at (11.20), p. 281.
