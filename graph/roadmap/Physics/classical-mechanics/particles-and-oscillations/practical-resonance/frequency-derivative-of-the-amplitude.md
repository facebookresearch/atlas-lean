# Frequency derivative of the steady displacement amplitude

Fix $m,k,c,F_0>0$ in the driven oscillator $m x''+c x'+kx=F_0\cos(\omega t)$. Write $p=c/(2m)$, $\omega_0=\sqrt{k/m}$ and let $C(\omega)$ be the displacement amplitude of its steady response. At each driving frequency $\omega>0$,

$$
C'(\omega)=\frac{-2F_0\omega\,(2p^2+\omega^2-\omega_0^2)}{m\bigl((2p\omega)^2+(\omega_0^2-\omega^2)^2\bigr)^{3/2}}.
$$

## Depends on

- [Practical resonance frequency and amplitude](practical-resonance-frequency-and-amplitude.md): $C$ is the displacement amplitude as a function of the driving frequency.
- [Damping rate of the forced-oscillator convention](../forced-damped-oscillator-and-resonance/atlas-damping.md)
- [Natural angular frequency of the forced-oscillator convention](../forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): here the derivative is in $\omega$, not in time.

## Proof depends on

- [Amplitude of the forced damped oscillator's steady state](../forced-damped-oscillator-and-resonance/damped-oscillator-amplitude.md): the numerator in its convention is the driving force per unit mass, $F_0/m$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): differentiate the amplitude formula as a function of frequency.

## Expansion

Attach the derivative of the reciprocal square root on positive arguments used in differentiating the response amplitude in Lebl, §2.6.2, pp. 114–115.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §2.6.2, equation (2.8) and parameters on p. 113, amplitude on p. 114 and the displayed frequency derivative below Figure 2.8 on p. 115.
