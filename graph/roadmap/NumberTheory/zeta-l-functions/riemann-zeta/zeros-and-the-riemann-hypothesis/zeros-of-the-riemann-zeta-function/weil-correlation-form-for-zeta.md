# Correlation form of the Weil identity for zeta

Fix a real $L>0$ and put $X=e^L$. Let $f,g:\mathbb R\to\mathbb C$ be twice continuously differentiable, both supported in $[-L/2,L/2]$. Use the [test transform](weil-test-transform.md) $h_v(z)=\int_{\mathbb R}v(u)e^{izu}\,du$. Take $\rho$ over the distinct zeros of the Riemann zeta function $\zeta$ with $0<\operatorname{Re}\rho<1$, including both signs of the ordinate. Write $m_\rho$ for the order of vanishing at $\rho$ and $\gamma_\rho=(\rho-1/2)/i$.

For real $t$ set $s_t=1/2+it$. Write $\psi=\Gamma'/\Gamma$ for the digamma function and $\Lambda$ for the von Mangoldt function. Define the density by

$$\begin{aligned}
\nu_X(t)={}&\frac{\operatorname{Re}\psi(1/4+it/2)-\log\pi}{2\pi}
 +\frac{1}{2\pi(1/4+t^2)}+\frac1\pi\operatorname{Re}\frac{X^{s_t}-1}{s_t}\\
&-\frac1\pi\sum_{1\le n\le X}\frac{\Lambda(n)}{\sqrt n}\cos(t\log n),
\end{aligned}$$

where $X^{s_t}=\exp(Ls_t)$ and the sum is over integers. The following series and integral converge absolutely and agree:

$$\sum_\rho m_\rho h_f(\gamma_\rho)\overline{h_g(\overline{\gamma_\rho})}
=\int_{\mathbb R}h_f(t)\overline{h_g(t)}\nu_X(t)\,dt.$$

## Depends on

- [Test transform for the zeta explicit formula](weil-test-transform.md)
- [The open critical strip](open-critical-strip.md)
- [Count with multiplicity](count-with-multiplicity.md)
- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/the-von-mangoldt-function/von-mangoldt-function.md)

## Proof depends on

- [Weil identity for the strip zeros of zeta](weil-identity-for-strip-zeros.md)
- [Complex transform of the correlation test](weil-correlation-transform.md)

## Expansion

Separate the support and differentiability of the correlation test, integrability against the gamma density, and the representations of the pole and prime terms as real-line integrals.

## Sources

- Anthropic, *Zeta23*, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`: [`mu, PiX, PX, nuX, gammaOf`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Defs.lean#L83-L105), [`Wsummand, W`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Defs.lean#L164-L170), [`ExplicitFormulaPaper`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Hypotheses.lean#L48-L53), [`PaperInputs.EF`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Hypotheses.lean#L147-L149), [`zetaEF, paperInputs_zeta`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Final.lean#L288-L291), [`explicitFormulaPaper_of_lit`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ExplicitFormula/Bridge.lean#L191-L201), [`prop_EF_of_lit`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ExplicitFormula.lean#L703-L731), [`prime_term`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ExplicitFormula.lean#L338-L341), [`pole_term`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ExplicitFormula.lean#L557-L560).
- [Library build and axiom audit](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L204-L221), carried over by the [comment revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L236-L247) and the [layout revision note](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/AUDIT.md#L251-L277).
