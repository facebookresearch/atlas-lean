# Hinged beam released from a parabolic deflection

Let $f(x)=x(x-1)/10$ on $(0,1)$. Its sine series is

$$f(x)=-\frac{4}{5\pi^3}\sum_{\substack{n\ge1\\ n\ \mathrm{odd}}}\frac{\sin(n\pi x)}{n^3}\qquad(0<x<1),$$

so the separated series of the hinged unit beam released from $f$ with $a>0$ is

$$-\frac{4}{5\pi^3}\sum_{\substack{n\ge1\\ n\ \mathrm{odd}}}\frac{\sin(n\pi x)\cos(a^2n^2\pi^2 t)}{n^3}.$$

The even modes are absent and each odd coefficient is negative.

## Depends on

- [Hinged unit beam released from rest](hinged-unit-beam-released-from-rest.md)
- [Simply supported beam mode](../beam-modes-simply-supported-mode-and-clamped-fre/beam-mode.md)
- [Convergence of a series in order](../../../../Analysis/sequences-and-series/convergence/numerical-series/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Sine-series displacement of a hinged beam released from rest](released-beam-displacement-series.md): use the sine coefficients of the parabolic profile as the modal amplitudes.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md): the pointwise convergence input for recovering the initial profile from its sine series; Lebl's route is the piecewise smooth Theorem 4.3.1, p. 211.

## Expansion

Attach the evaluation of the sine coefficients of $x(x-1)/10$ stated in Lebl, §5.2, Example 5.2.1, p. 284.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.2, Example 5.2.1, p. 284, following (5.5) on p. 282; §4.3, Theorem 4.3.1, p. 211, and §4.4.2, Theorem 4.4.1, p. 220, for recovery from the sine series.
