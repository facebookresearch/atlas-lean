# Sine-series representation of a fixed-end string displacement

For the fixed-end string of length $L>0$ and speed $a>0$, write $q_n=n\pi/L$ and $\omega_n=a q_n$ for $n\ge1$. Let $c_n$ and $b_n$ be the Fourier sine coefficients of the initial displacement $f$ and velocity $g$, respectively. For either profile $h$ its coefficient is $(2/L)\int_0^L h(s)\sin(q_ns)\,ds$, with the integral assumed to exist. Suppose the two sine series represent their data at each $0<x<L$:

$$f(x)=\sum_{n=1}^{\infty}c_n\sin(q_nx),\qquad g(x)=\sum_{n=1}^{\infty}b_n\sin(q_nx).$$

The displacement has the separated-series representation

$$u(x,t)=\sum_{n=1}^{\infty}\sin(q_nx)\left[c_n\cos(\omega_nt)+\frac{b_n}{\omega_n}\sin(\omega_nt)\right].$$

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](fixed-end-string-problem.md)
- [Wavenumber k = 2π/λ of a wavelength λ](../frequency-wavenumber-and-wavelength/wavenumber.md)
- [Angular frequency ω = 2πν of a frequency ν](../frequency-wavenumber-and-wavelength/angular-frequency.md)
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md): each series sums in increasing mode number.

## Proof depends on


- [Normal modes of a string with fixed ends](normal-modes-of-a-string-with-fixed-ends.md): the displacement-only and velocity-only partial sums are finite combinations of these separated modes.
- [Finite modal sums solve the fixed-end string problem with truncated initial data](fixed-end-string-finite-modal-sum.md)

## Expansion

Let $u_N$ be the first $N$ terms of the displacement series, and let $f_N$ and $g_N$ be the corresponding partial sums of the data series. The finite modal sum theorem gives $u_N(x,0)=f_N(x)$ and $\partial_t u_N(x,0)=g_N(x)$ for $0<x<L$, so these values converge to $f(x)$ and $g(x)$, respectively, by hypothesis. Justify convergence of $u_N(x,t)$ for positive times and identify its limit as the fixed-end displacement in the intended solution class, specifying any additional regularity or boundary compatibility needed. Separately prove that the limiting displacement has right time derivative $g(x)$ at $t=0$ for each interior point; convergence of the finite-sum derivatives at time zero does not prove this.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.7, Theorem 4.7.1, equation (4.14), p. 246, following the split into (4.11) and (4.12) on pp. 244–246; §4.4.2, pp. 219–220, for the sine coefficients.
