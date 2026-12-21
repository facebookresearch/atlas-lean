# Fourier transformation of the oscillator ladder operators

On the polynomial–Gaussian domain $D$ of the one-dimensional unit-frequency oscillator, let $A_+ f=(xf-f')/\sqrt2$ and $A_- f=(xf+f')/\sqrt2$. Use the angular-frequency Fourier transform with unitary normalization,

$$
(\mathcal F f)(\xi)=\frac1{\sqrt{2\pi}}\int_{\mathbb R}e^{-ix\xi} f(x)\,dx.
$$

For each $f\in D$, applying either ladder operator before the transform gives

$$
\mathcal F(A_+ f)=-i A_+(\mathcal F f),\qquad
\mathcal F(A_- f)= i A_-(\mathcal F f).
$$

## Depends on

- [Unit-frequency oscillator on polynomial multiples of a Gaussian](unit-frequency-oscillator-on-polynomial-gaussians.md)
- [Creation operator on Schwartz space](../particle-in-a-box-and-one-dimensional-models/creation.md)
- [Annihilation operator on Schwartz space](../particle-in-a-box-and-one-dimensional-models/annihilation.md)
- [Fourier transform in angular frequency](../../../Analysis/harmonic-analysis/wavelets/wavelet-scattering-transform/angular-fourier.md) (multiplied here by $(2\pi)^{-1/2}$)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Fourier transform of mixed partial derivatives of a Schwartz function](../../../Analysis/harmonic-analysis/continuous-character-fourier-integrals/fourier-transform-of-schwartz-mixed-partials.md)

## Expansion

- Prove that every $f\in D$ is smooth and that $x\mapsto x^\beta f^{(\gamma)}(x)$ is bounded on $\mathbb R$ for all integers $\beta,\gamma\ge0$ (stated without proof in Teschl, 2014, §8.2, (8.22), p. 210).
- Prove that $\mathcal F\bigl(x\mapsto xf(x)\bigr)(\xi)=i\,\frac{d}{d\xi}(\mathcal F f)(\xi)$ for every $f\in D$ and every $\xi\in\mathbb R$ (Teschl, 2014, §7.1, Lemma 7.1, (7.4), pp. 187–188).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=226), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.3, p. 213, (8.37), and p. 214, intertwining identities between (8.47) and (8.48); §7.1, pp. 187–188, (7.3)–(7.4).
