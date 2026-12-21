# Fourier commutation of the unit-frequency oscillator

Let $Hf=-f''+x^2 f$ on its one-dimensional polynomial–Gaussian domain $D$ at unit frequency. For the Fourier transform $\mathcal F$ with kernel $(2\pi)^{-1/2}e^{-ix\xi}$, applying the oscillator and taking the transform commute on this domain:

$$
\mathcal F(Hf)=H(\mathcal F f)\qquad(f\in D).
$$

## Depends on

- [Unit-frequency oscillator on polynomial multiples of a Gaussian](unit-frequency-oscillator-on-polynomial-gaussians.md)
- [Fourier transform in angular frequency](../../../Analysis/harmonic-analysis/wavelets/wavelet-scattering-transform/angular-fourier.md) (multiplied here by $(2\pi)^{-1/2}$)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Fourier transform of mixed partial derivatives of a Schwartz function](../../../Analysis/harmonic-analysis/continuous-character-fourier-integrals/fourier-transform-of-schwartz-mixed-partials.md)

## Expansion

- Prove that every $f\in D$ is smooth and that $x\mapsto x^\beta f^{(\gamma)}(x)$ is bounded on $\mathbb R$ for all integers $\beta,\gamma\ge0$ (stated without proof in Teschl, 2014, §8.2, (8.22), p. 210).
- Prove that $\mathcal F\bigl(x\mapsto xf(x)\bigr)(\xi)=i\,\frac{d}{d\xi}(\mathcal F f)(\xi)$ for every $f\in D$ and every $\xi\in\mathbb R$ (Teschl, 2014, §7.1, Lemma 7.1, (7.4), pp. 187–188).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=226), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.3, pp. 212–213, (8.35)–(8.39), and p. 214, (8.47); §7.1, p. 187, (7.3).
