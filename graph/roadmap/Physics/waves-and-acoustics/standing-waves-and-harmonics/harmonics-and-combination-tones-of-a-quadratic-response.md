# Harmonics and combination tones of a quadratic response

A memoryless response $y = ax+bx^2$ to the two-tone input $x = A_1\cos\omega_1t + A_2\cos\omega_2t$ can contain a constant term, the input tones, the second harmonics $2\omega_1$, $2\omega_2$, and the combination tones $\omega_1\pm\omega_2$, with explicit amplitudes.

For real $a,b,A_1,A_2,\omega_1,\omega_2$,

$$y = \frac{b(A_1^2+A_2^2)}{2} + aA_1\cos\omega_1t + aA_2\cos\omega_2t + \frac{bA_1^2}{2}\cos2\omega_1t + \frac{bA_2^2}{2}\cos2\omega_2t + bA_1A_2\left(\cos(\omega_1+\omega_2)t+\cos(\omega_1-\omega_2)t\right).$$

If $\omega_1,\omega_2>0$ and the numbers $0,\omega_1,\omega_2,2\omega_1,2\omega_2,\omega_1+\omega_2,|\omega_1-\omega_2|$ are pairwise distinct, this is, after the terms with zero coefficient are omitted, the unique expansion of $y$ as a finite sum of cosines of distinct nonnegative frequencies with nonzero real coefficients, so each signed coefficient is the amplitude of that spectral line, and its absolute value the line's magnitude. A cubic term gives $(A\cos\omega t)^3 = \tfrac{A^3}{4}(3\cos\omega t+\cos3\omega t)$. More generally, let $f:\mathbb R\to\mathbb R$ be continuous and odd, $A\in\mathbb R$, $\omega>0$, $z(t)=f(A\cos(\omega t))$, and $T=2\pi/\omega$. Then $z$ has period $T$ and $z(t+T/2)=-z(t)$. Over $[0,T]$ all sine and cosine coefficient integrals exist; the DC coefficient, every even cosine coefficient and every sine coefficient vanish.

## Expansion

Expand the square with $\cos^2\theta = \tfrac12(1+\cos2\theta)$ and $2\cos\alpha\cos\beta = \cos(\alpha+\beta)+\cos(\alpha-\beta)$. Uniqueness follows from the linear independence of $\cos\nu t$ for distinct $\nu\ge0$ (their mean products over long times vanish). The energy of a periodic tone splits over its harmonics by Parseval's theorem for Fourier series.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 50-2, 50-5 and 50-6: [Chapter 50](https://www.feynmanlectures.caltech.edu/I_50.html).
