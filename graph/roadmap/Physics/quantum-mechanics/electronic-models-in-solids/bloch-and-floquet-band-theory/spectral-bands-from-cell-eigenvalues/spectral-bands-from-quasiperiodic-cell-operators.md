# Spectral bands from quasiperiodic cell operators

Let $V$ be a smooth real potential on $\mathbb R^d$ periodic under a full-rank lattice $\Gamma$, and let $L=-\tfrac12\Delta+V$ on $L^2(\mathbb R^d)$ with domain $H^2(\mathbb R^d)$. For quasimomentum $k$ modulo the reciprocal lattice $\Gamma^*=\{p:p\cdot a\in2\pi\mathbb Z\text{ for every }a\in\Gamma\}$, let $L(k)$ act by the same differential expression on a lattice cell, with $H^2_{\rm loc}$ extensions satisfying $u(x+a)=e^{ik\cdot a}u(x)$. Each cell spectrum is discrete; write its eigenvalues in nondecreasing order, repeated with multiplicity, as $E_1(k),E_2(k),\ldots$. The spectrum in the whole space is the union of the closed bands

$$\sigma(L)=\bigcup_{n\ge1}\left[\min_{k\in\mathbb R^d/\Gamma^*}E_n(k),\ \max_{k\in\mathbb R^d/\Gamma^*}E_n(k)\right].$$

The union need not be disjoint. Discreteness concerns each fixed cell operator, not the whole-space operator.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev class `W^{k,p}(U)`](../../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Lattice spanned by a basis matrix](../../../../../Geometry/euclidean-geometry/isometries-and-symmetry/crystallographic-restriction-point-groups-and-el/basis-lattice.md)
- [Dual lattice](../../../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md): the linked convention pairs into $\mathbb Z$; the reciprocal lattice for the phase $e^{ik\cdot a}$ is $2\pi$ times that lattice.
- [Exponential characters are continuous](../../../../../Analysis/harmonic-analysis/fourier-series/exp-char-continuous.md): put the frequency parameter in the linked character equal to $k/(2\pi)$ for angular quasimomentum.

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../../../../Analysis/harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): Ivrii starts with a spatial Fourier integral. The Fourier isometry is the whole-space input, not the full identification of the periodic operator with a direct integral.
- [Change of variables on an injective differentiable image](../../../../../Analysis/real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): split frequency space into translates of a reciprocal basis cell and translate the integral on each cell back to the reference cell. This isolates the periodic Fourier modes for each quasimomentum.

## Expansion

Attach the periodic fiber decomposition on $L^2$, compact resolvent on each twisted cell, and the continuous ordered eigenvalue branches used to identify the spectrum of the direct integral with the union in (13.4.10)–(13.4.11), pp. 386, 388. The Fourier regrouping alone is not a proof of these spectral facts.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=396), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.8, (13.4.10)–(13.4.11), pp. 385–386, with the kinetic convention (13.4.5), p. 384, and the direct-integral explanation in §13.4.3, p. 388. The reciprocal lattice and quasiperiodic translation law are Definition 4.B.3 and (4.B.12), pp. 171–172.
