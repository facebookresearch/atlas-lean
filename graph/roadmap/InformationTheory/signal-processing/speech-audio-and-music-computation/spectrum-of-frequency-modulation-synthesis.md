# Bessel-function spectrum of frequency-modulation synthesis

Frequency-modulation synthesis produces rich spectra from two sinusoidal oscillators. One oscillator modulates the instantaneous frequency of the other. The resulting signal is a sum of sinusoids at the carrier frequency plus and minus every multiple of the modulating frequency, with amplitudes given by Bessel functions of the modulation index.

**Theorem.** For real numbers $I$ (the modulation index), $\omega_c$ (carrier) and $\omega_m$ (modulating angular frequency), and every real $t$,

$$\sin\big(\omega_c t + I \sin(\omega_m t)\big) = \sum_{n=-\infty}^{\infty} J_n(I)\, \sin\big((\omega_c + n\omega_m)\, t\big),$$

where $J_n$ is the Bessel function of the first kind of integer order $n$, and the series converges absolutely. Since $J_{-n}(I) = (-1)^n J_n(I)$, the term at the lower sideband $\omega_c - n\omega_m$ has amplitude $(-1)^n J_n(I)$ and the term at the upper sideband $\omega_c + n\omega_m$ has amplitude $J_n(I)$.

The identity follows from the generating function of the Bessel functions,

$$e^{\frac12 z (w - w^{-1})} = \sum_{k=-\infty}^{\infty} w^k J_k(z), \qquad z \in \mathbb C,\ w \in \mathbb C \setminus \{0\}.$$

Setting $w = e^{i\theta}$ with $\theta$ real gives the Jacobi–Anger expansion $e^{i z \sin\theta} = \sum_k J_k(z) e^{i k \theta}$. Put $z = I$ and $\theta = \omega_m t$, multiply by $e^{i\omega_c t}$, and take imaginary parts, using that $J_k(I)$ is real for real $I$.

**Consequences.** Let $\omega_c, \omega_m > 0$. A term with $\omega_c + n\omega_m < 0$ equals $-J_n(I) \sin(|\omega_c + n\omega_m|\, t)$, so it contributes to the partial at $|\omega_c + n\omega_m|$ with reversed sign.

1. *Collisions.* Distinct $n$ give distinct values $\omega_c + n\omega_m$. Two terms $n \ne n'$ fall on the same partial exactly when $\omega_c + n\omega_m = -(\omega_c + n'\omega_m)$, that is, $2\omega_c = -(n + n')\,\omega_m$; with $\omega_c+n\omega_m>0$, the amplitude of the resulting positive-frequency partial is $J_n(I)-J_{n'}(I)$. A term with $\omega_c + n\omega_m = 0$ vanishes identically. Neither happens unless $2\omega_c / \omega_m$ is an integer.
2. *Commensurable frequencies.* If $\omega_c / \omega_m = N_1 / N_2$ with coprime positive integers $N_1, N_2$, every partial frequency $|\omega_c + n\omega_m|$ is an integer multiple of $\omega_0 = \omega_m / N_2 = \omega_c / N_1$, and the signal is periodic with period $2\pi/\omega_0$. The partials actually present need not include $\omega_0$ or have greatest common divisor $\omega_0$, since a partial disappears when its amplitude is zero. For example, at $I = 0$ only the carrier $N_1 \omega_0$ remains.
3. *Incommensurable frequencies.* If $\omega_c / \omega_m$ is irrational and $I \ne 0$, the partials present are not all integer multiples of one common frequency. At least two $J_n(I)$ are nonzero: if only $J_n(I)$ were, the Jacobi–Anger expansion would force $|J_n(I)| = 1$ and $I \sin\theta - n\theta$ constant, so $I = 0$. Two partials $|\omega_c + n\omega_m|$ and $|\omega_c + n'\omega_m|$ with $n \ne n'$ have irrational ratio, so they are not both integer multiples of one frequency. At $I = 0$ only the carrier remains, since $J_0(0) = 1$ and $J_n(0) = 0$ for $n \ne 0$.
4. *Coefficient energy and signal power.* By $J_{-n} = (-1)^n J_n$ and $J_0^2(I) + 2\sum_{k \ge 1} J_k^2(I) = 1$, the coefficients satisfy $\sum_{n \in \mathbb Z} J_n(I)^2 = 1$. This is Parseval's identity for the unit-modulus function $\theta \mapsto e^{iI\sin\theta}$, a statement about coefficients. When $2\omega_c/\omega_m$ is not an integer, the partials are the distinct frequencies $|\omega_c + n\omega_m|$ with amplitudes $\pm J_n(I)$, and the time-average power of the real signal $\sin(\omega_c t + I \sin \omega_m t)$ is $\frac12 \sum_n J_n(I)^2 = \frac12$. When there are collisions, it is $\frac12$ times the sum of the squared combined amplitudes over the partials present, which can differ from $\frac12$.

## Depends on

- [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md)

## Proof depends on

- [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md)
- [Parseval's identity on the circle](../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Expansion

- Prove that $J_{-n}(x)=(-1)^nJ_n(x)$ for every integer $n$ and every complex $x$ (The mathlib Community, 2026, `Complex.besselJ_neg_int`).
- Prove that for every $z\in\mathbb C$ and $w\in\mathbb C\setminus\{0\}$, $e^{z(w-w^{-1})/2}=\sum_{k\in\mathbb Z}w^kJ_k(z)$, the series converging absolutely (stated without proof in Olver et al., 2026, DLMF 10.12.1).
- Prove that for every $f\in L^2$ of the circle $\mathbb R/T\mathbb Z$ with its normalized Haar measure, $\sum_{n\in\mathbb Z}|\hat f(n)|^2=\int|f|^2$, where $\hat f(n)$ is the $n$th Fourier coefficient (The mathlib Community, 2026, `hasSum_sq_fourierCoeff`).

Derive the generating function and the absolute convergence of the Bessel expansion from the power series of J_n; the Laurent series converges absolutely on |w| = 1. Obtain Σ_n J_n(I)² = 1 from Parseval's identity on the circle applied to θ ↦ e^{iI sin θ}, or from DLMF 10.23.3 with 10.4.1. For the power statement, group the absolutely convergent series by partial and average its square over time: sin(at) sin(bt) has time average ½ if a = b > 0 and 0 if a ≠ b with a, b > 0. Check the grouping of partials in the commensurable case and the collision condition 2ω_c = −(n + n')ω_m.

## Sources

- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, Release 1.2.8 of 2026-09-15, [https://dlmf.nist.gov/](https://dlmf.nist.gov/). §10.12, [equation 10.12.1](https://dlmf.nist.gov/10.12.E1) (generating function, for z ∈ ℂ and t ∈ ℂ ∖ {0}); §10.4, [equation 10.4.1](https://dlmf.nist.gov/10.4.E1) (J₋ₙ = (−1)ⁿJₙ); §10.23(ii), [equation 10.23.3](https://dlmf.nist.gov/10.23.E3) (J₀² + 2 Σₖ Jₖ² = 1, a special case of Neumann's addition theorem 10.23.2).
- J. M. Chowning, "The synthesis of complex audio spectra by means of frequency modulation", *Journal of the Audio Engineering Society* 21(7) (1973), 526–534, [AES E-Library 1954](https://aes.org/publications/elibrary/elibrary-page/?id=1954). The frequency-modulation synthesis model and its Bessel-function sideband spectrum (attribution).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Mathlib/Analysis/SpecialFunctions/Bessel.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Bessel.lean): `Complex.besselJ_neg_int`.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Mathlib/Analysis/Fourier/AddCircle.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean): `hasSum_sq_fourierCoeff`.
