# Damping threshold for practical resonance

Fix $m,k,c,F_0>0$ in $m x''+c x'+kx=F_0\cos(\omega t)$, and let $C(\omega)$ denote the displacement amplitude of the steady response. Set $p=c/(2m)$ and $\omega_0=\sqrt{k/m}$.

- If $\omega_0^2>2p^2$, the practical resonance frequency is $\omega_r=\sqrt{\omega_0^2-2p^2}$. It lies below $\omega_0$ and tends to $\omega_0$ as $c$ decreases to zero with the other parameters fixed.
- If $\omega_0^2\le 2p^2$, the amplitude increases as the positive driving frequency decreases. On $\omega\ge0$ the maximum is at $\omega=0$, so there is no practical resonance at a positive frequency.

## Depends on

- [Practical resonance frequency and amplitude](practical-resonance-frequency-and-amplitude.md)
- [Damping rate of the forced-oscillator convention](../forced-damped-oscillator-and-resonance/atlas-damping.md)
- [Natural angular frequency of the forced-oscillator convention](../forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Frequency derivative of the steady displacement amplitude](frequency-derivative-of-the-amplitude.md): its sign distinguishes the interior peak from the maximum at the boundary.
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the derivative sign gives strict increase or decrease between any two frequencies on the corresponding side of the peak.
- [Unique minimizer at a turning point](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-min-on-icc-iff-of-strict-anti-on-of-s.md): applied to $-C$ on a finite interval containing the interior peak and the comparison frequency.
- [Derivatives and integrals of power laws](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): exponent $1/2$ gives continuity of the square root at the positive limit $\omega_0^2$.

## Related topics

- [Absorbed power and half-power width of a driven damped oscillator](../forced-damped-oscillator-and-resonance/half-power-width-of-a-driven-oscillator.md): maximizes mean absorbed power instead of displacement amplitude.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §2.6.2, pp. 115–116, derivative below Figure 2.8 and the two cases and weak-damping limit immediately following it.
