# Sine-series representation of a fixed-end string displacement

For the fixed-end string of length $L>0$ and speed $a>0$, write $q_n=n\pi/L$ and $\omega_n=a q_n$ for $n\ge1$. Let $c_n$ and $b_n$ be the Fourier sine coefficients of the initial displacement $f$ and velocity $g$, respectively. For either profile $h$ its coefficient is $(2/L)\int_0^L h(s)\sin(q_ns)\,ds$, with the integral assumed to exist. Suppose the two sine series represent their data at each $0<x<L$:

$$f(x)=\sum_{n=1}^{\infty}c_n\sin(q_nx),\qquad g(x)=\sum_{n=1}^{\infty}b_n\sin(q_nx).$$

Suppose also that $\sum_{n\ge1}(n^2|c_n|+n|b_n|)<\infty$. The pointwise representations alone are not enough: for $f=1$ and $g=0$ the odd reflection solution jumps along the line $x=at$.

The displacement, understood as the $C^2$ solution on $[0,L]\times[0,\infty)$, has the separated-series representation

$$u(x,t)=\sum_{n=1}^{\infty}\sin(q_nx)\left[c_n\cos(\omega_nt)+\frac{b_n}{\omega_n}\sin(\omega_nt)\right].$$

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](fixed-end-string-problem.md)
- [Wavenumber k = 2π/λ of a wavelength λ](../frequency-wavenumber-and-wavelength/wavenumber.md)
- [Angular frequency ω = 2πν of a frequency ν](../frequency-wavenumber-and-wavelength/angular-frequency.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): each series sums in increasing mode number.

## Proof depends on


- [Normal modes of a string with fixed ends](normal-modes-of-a-string-with-fixed-ends.md): the displacement-only and velocity-only partial sums are finite combinations of these separated modes; its item 2 gives the solution for finite sums.
- [Weighted coefficient criterion for a classical string wave](classical-fixed-end-waves-from-summable-modal-data.md): on a string of length one, the summability condition makes the series a $C^2$ solution.

## Expansion

Let $u_N$ be the first $N$ terms of the displacement series, and let $f_N$ and $g_N$ be the corresponding partial sums of the data series. Item 2 of the page on normal modes gives $u_N(x,0)=f_N(x)$ and $\partial_t u_N(x,0)=g_N(x)$ for $0<x<L$, so these values converge to $f(x)$ and $g(x)$, respectively, by hypothesis. Rescale the weighted coefficient criterion from length one to length $L$: under the summability condition the series and its termwise derivatives up to order two converge uniformly, so the sum is a $C^2$ solution with fixed ends, initial displacement $f$ and initial velocity $g$. The uniform convergence of the differentiated series is what gives the time derivative at $t=0$; convergence of the finite-sum derivatives at time zero alone does not. It remains to prove uniqueness among $C^2$ solutions, for instance from energy conservation for the difference of two solutions.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.7, Theorem 4.7.1, equation (4.14), p. 246, following the split into (4.11) and (4.12) on pp. 244–246; §4.4.2, pp. 219–220, for the sine coefficients.
