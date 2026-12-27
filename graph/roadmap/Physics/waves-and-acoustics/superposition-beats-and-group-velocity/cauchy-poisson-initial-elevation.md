# Cauchy–Poisson Fourier solution for an initial elevation in deep water

Let $x\in\mathbb R$ be horizontal position, $y$ height and $t\ge 0$ time. Consider an inviscid, incompressible liquid of constant positive density in $y<0$, with a quiescent reference state. Gravity acts downwards with acceleration $g>0$. Use the linear irrotational model with constant external pressure and no surface tension. Write $\eta$ for surface elevation and $-\nabla\phi$ for velocity, with the gradient taken in $(x,y)$.

Prescribe a real Schwartz function $f$ on $\mathbb R$ as the initial elevation and start with zero velocity. For each wavenumber $k>0$ put

$$
\omega(k)=\sqrt{gk},\qquad B(k,x)=\int_{\mathbb R} f(s)\cos(k(x-s))\,ds.
$$

Then the following superposition gives a classical solution:

$$
\begin{aligned}
\eta(x,t)&=\frac{1}{\pi}\int_0^\infty B(k,x)\cos(\omega(k)t)\,dk,\\
\phi(x,y,t)&=\frac{g}{\pi}\int_0^\infty B(k,x)e^{ky}\frac{\sin(\omega(k)t)}{\omega(k)}\,dk.
\end{aligned}
$$

Specifically, $\phi_{xx}+\phi_{yy}=0$ for $y<0$, with $\nabla\phi\to 0$ as $y\to-\infty$ at fixed $x,t$. At the mean surface these functions satisfy

$$
\phi_t(x,0,t)=g\eta(x,t),\qquad \eta_t(x,t)=-\phi_y(x,0,t).
$$

The initial values are $\eta(x,0)=f(x)$ and $\phi(x,y,0)=0$ for $y\le 0$. Derivatives are pointwise, taken from inside the domain at its boundary.

## Depends on

- [Schwartz functions and their seminorm topology](../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Fourier transform on the Schwartz space](../../../Analysis/harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Integrability from polynomial decay](../../../Analysis/partial-differential-equations/elliptic-equations/ornstein-uhlenbeck-uniqueness/integrable-of-poly-decay.md)
- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Remarks

The source's claims beyond the statement above. For a concentrated unit disturbance, Lamb (Art. 241, (6)–(11), p. 396) uses [stationary phase](../../../Analysis/distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md) to select the rightward modes whose [group velocity](group-velocity-of-a-wave-packet.md) is $x/t$ at $x,t>0$. This is a separate asymptotic argument, not a step in the Fourier solution.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 227, (1)–(6), pp. 363–364, and Art. 228, (10), (12)–(13), p. 365 (model, velocity sign and decay with depth); Art. 238, (1)–(7), p. 384 (initial rest and both integrals); Art. 241, (6)–(11), p. 396 (remark). Here $\omega$ replaces $\sigma$, $B$ abbreviates the inner integral, and the Schwartz hypothesis specifies a class of localised data for Lamb's Fourier calculation.
