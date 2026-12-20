# Odd modes in the displacement of a string plucked at its midpoint

A string of length $2$ with both ends fixed has wave speed $1$. It is released from rest with the piecewise linear profile joining $(0,0)$, $(1,1/10)$ and $(2,0)$. Let $c_n$ be the sine coefficients of this profile.

For $0\le x\le 2$ and $t\ge 0$, the Fourier series for the displacement contains only odd spatial modes. With $q_j=(2j-1)\pi/2$ it is

$$
\begin{aligned}
u(x,t)
&=\sum_{j=1}^{\infty} c_{2j-1}\sin(q_j x)\cos(q_j t) \\
&=\sum_{j=1}^{\infty}
\frac{4(-1)^{j+1}}{5(2j-1)^2\pi^2}\sin(q_j x)\cos(q_j t).
\end{aligned}
$$

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](fixed-end-string-problem.md)
- [Sine coefficients of a string plucked at its midpoint](midpoint-pluck-sine-coefficients.md). These are the $c_n$ in the series.
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md). Sum in increasing order of the odd modes.

## Proof depends on

- [Odd periodic extension of fixed-end string data](odd-periodic-extension-of-fixed-end-data.md). The extension has period $4$.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md). Rescale the continuous piecewise linear extension to period $2\pi$ to recover the initial profile, including the midpoint.
- [Sine-series representation of a fixed-end string displacement](fixed-end-string-sine-series.md). Zero initial velocity leaves the cosine factors in time.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §4.7, Theorem 4.7.1 and Example 4.7.1, pp. 245–247, for the displacement series. See also §4.3, Theorem 4.3.1, p. 211, and §4.4, Theorem 4.4.1, p. 220, for convergence and the sine series of the odd extension.
