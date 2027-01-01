# Exponential Cardy-weighted mass concentration

Let $x_*=\operatorname{arsinh}(1)/\pi$. For every $0<\delta<x_*$ there is a finite constant $C_\delta$ such that for all $c\ge40$ and all $g\in\overline{\mathcal A}$,

$$
\int_0^{c'(x_*-\delta)^2/3}|g(t)|V(t)\,dt
\le C_\delta\,(c')^4 e^{-\kappa(\delta)c'}\,M[g].
$$

No feasibility or sign hypothesis on $g$ is imposed. Here $\kappa(\delta)$ is the explicit positive [Cardy deficit](strip-potential-and-zero-law.md). With an absolute constant $C_{\mathrm{conc}}$ one may take $C_\delta\le C_{\mathrm{conc}}\delta^{-5}$. The deficit satisfies

$$
\kappa(\delta)=\frac89\sqrt{2\sqrt2\,\pi}\,\delta^{3/2}(1+O(\delta))\quad(\delta\downarrow0),
\qquad \kappa(\delta)\ge\frac89\sqrt{2\pi}\,\delta^{3/2}\ge 2.228\,\delta^{3/2}\quad(0<\delta\le x_*).
$$

The concentration theorem is by hand. The endpoint $\delta=x_*$ in the deficit inequality does not enlarge the stated range of the mass estimate.

## Depends on

- [Admissible functional class](functional-class.md)
- [Cardy weight](cardy-weight-2.md)
- [Cardy-weighted mass](cardy-mass.md)
- [Slit-strip potential and deficit](strip-potential-and-zero-law.md)

## Proof depends on

- [Real-axis slit-strip bound with explicit tip dependence](real-axis-slit-strip-bound.md)

## Expansion


The [strip-edge bound](cardy-strip-edge-bound.md) controls the continued functional by its absolute Cardy mass, and the [real-axis bound](real-axis-slit-strip-bound.md) makes the loss in the distance to a slit tip explicit. To complete the proof, justify the kernel continuation, derive the slit-strip Poisson–Jensen inequality and the harmonic-measure entropy bound, then integrate the Cardy prefactor as in §6.7, (6.25), to account for the fourth power of $c'$. Treat $g\equiv0$ separately.

## Sources

- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [Theorem 3 and (6.1), pp. 26–27](https://hexagonmath.org/pdf/2611.00174v1#page=26).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [deficit constants and (6.2), p. 27](https://hexagonmath.org/pdf/2611.00174v1#page=27).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [Lemma 6.7 and proof, p. 35](https://hexagonmath.org/pdf/2611.00174v1#page=35).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [exact lower constant (C.17), p. 90](https://hexagonmath.org/pdf/2611.00174v1#page=90).
