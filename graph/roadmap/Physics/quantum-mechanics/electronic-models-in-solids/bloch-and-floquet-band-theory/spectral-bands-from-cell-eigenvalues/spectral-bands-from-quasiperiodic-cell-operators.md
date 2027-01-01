# Spectral bands from quasiperiodic cell operators

Let $V$ be a smooth real potential on $\mathbb R^d$ periodic under a full-rank lattice $\Gamma$, and let $L=-\tfrac12\Delta+V$ on $L^2(\mathbb R^d)$ with domain $H^2(\mathbb R^d)$. For quasimomentum $k$ modulo the reciprocal lattice $\Gamma^*=\{p:p\cdot a\in2\pi\mathbb Z\text{ for every }a\in\Gamma\}$, let $L(k)$ act by the same differential expression on a lattice cell, with $H^2_{\rm loc}$ extensions satisfying $u(x+a)=e^{ik\cdot a}u(x)$. Each cell spectrum is discrete; write its eigenvalues in nondecreasing order, repeated with multiplicity, as $E_1(k),E_2(k),\ldots$. The spectrum in the whole space is the union of the closed bands

$$\sigma(L)=\bigcup_{n\ge1}\left[\min_{k\in\mathbb R^d/\Gamma^*}E_n(k),\ \max_{k\in\mathbb R^d/\Gamma^*}E_n(k)\right].$$

The union need not be disjoint. Discreteness concerns each fixed cell operator, not the whole-space operator.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev class `W^{k,p}(U)`](../../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Lattice spanned by a basis matrix](../../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/point-groups-and-crystal-tensors/lattice-symmetries/basis-lattice.md)
- [Dual lattice](../../../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md): the linked convention pairs into $\mathbb Z$; the reciprocal lattice for the phase $e^{ik\cdot a}$ is $2\pi$ times that lattice.
- [Exponential characters are continuous](../../../../../Analysis/harmonic-analysis/fourier-series/exp-char-continuous.md): put the frequency parameter in the linked character equal to $k/(2\pi)$ for angular quasimomentum.
- [Quasiperiodic Schrödinger cell operator](quasiperiodic-cell-operator.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../../../../Analysis/harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): Ivrii starts with a spatial Fourier integral. The Fourier isometry is the whole-space input, not the full identification of the periodic operator with a direct integral.
- [Change of variables on an injective differentiable image](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): first regroup a rapidly decreasing Fourier amplitude over translates of a half-open reciprocal fundamental cell, using translation invariance on each cell. The inner reciprocal-lattice Fourier series is periodic in the spatial variable; multiplying it by $e^{ik\cdot x}$ gives the required quasiperiodic factor. The $L^2$ operator decomposition is a separate input.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): once continuity of $E_n$ on the compact momentum torus is known, apply the theorem to $E_n$ and $-E_n$ to attain both band edges.
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): join a minimizing momentum to a maximizing momentum by the projection of a straight line between lifts; the continuous band function attains every intermediate energy along this path.
- [Bloch translation law for shifted Fourier series](fourier-folding-quasiperiodicity.md)

## Expansion

Extend the Fourier-cell construction in Ivrii, §13.4.3, p. 388, to a unitary map on $L^2$ and prove that it carries the whole-space operator, including its domain, to the direct integral of the twisted cell operators. Characterize the spectrum of that direct integral, accounting for its dependence on the fibers up to sets of measure zero, and justify why the union of the fiber spectra needs no additional closure in the band formula (13.4.10)–(13.4.11), p. 386. Prove compact resolvent for each twisted cell operator; Example 13.4.8, p. 386, asserts cell discreteness without proof. Prove continuity on the reciprocal torus of each ordered cell eigenvalue, counted with multiplicity, to justify the band intervals in (13.4.10), p. 386.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=396), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.8, (13.4.10)–(13.4.11), pp. 385–386, with the kinetic convention (13.4.5), p. 384, and the direct-integral explanation in §13.4.3, p. 388. The reciprocal lattice and quasiperiodic translation law are Definition 4.B.3 and (4.B.12), pp. 171–172.
- For the frequency tiling see [the fundamental-domain theorem for a basis lattice](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/ZLattice/Basic.lean#L350-L357), applied to the reciprocal basis. Pinned Physlib’s [band spectrum for a continuous Hermitian matrix symbol](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/CondensedMatter/Bloch/Spectrum.lean#L381-L389) concerns lattice wavefunctions with finitely many internal states per site. It is not an implementation of the unbounded differential operator on continuum cells.
