# Fourier phase of the normalized Hermite functions

Let $\psi_n$ be the $n$th normalized Hermite function of the one-dimensional unit-frequency oscillator. With the Fourier transform defined by

$$
(\mathcal F f)(\xi)=\frac1{\sqrt{2\pi}}\int_{\mathbb R} f(x)e^{-ix\xi}\,dx,
$$

each $\psi_n$ is a Fourier eigenfunction. Its eigenvalue is determined by its index:

$$
\mathcal F\psi_n=(-i)^n\psi_n\qquad(n=0,1,2,\ldots).
$$

## Depends on

- [Normalized Hermite functions by successive creation](normalized-states-by-successive-creation.md)
- [Fourier transform in angular frequency](../../../Analysis/harmonic-analysis/wavelets/wavelet-scattering-transform/angular-fourier.md) (multiplied here by $(2\pi)^{-1/2}$)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

- [Fourier transformation of the oscillator ladder operators](fourier-intertwining-of-oscillator-ladder-operators.md)
- [Harmonic-oscillator ground state](../particle-in-a-box-and-one-dimensional-models/osc-fun0.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)

## Expansion

Attach the ground-state identity $\mathcal F\psi_0=\psi_0$ in the normalized angular-frequency convention, as invoked from Lemma 7.3 after (8.48), §8.3, p. 214.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=226), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.3, p. 214, (8.48), with the ladder construction (8.41)–(8.42) on p. 213 and §7.1, Lemma 7.3, (7.8), pp. 188–189.
