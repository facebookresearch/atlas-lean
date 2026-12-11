# Exponential envelope of an underdamped free displacement

For a free mass–spring–damper with $m,k,c>0$ and $c^2<4mk$, set $p=c/(2m)$ and $\omega_1=\sqrt{k/m-p^2}$. Write the displacement in the form

$$x(t)=e^{-pt}\bigl(A\cos(\omega_1t)+B\sin(\omega_1t)\bigr).$$

With $C=\sqrt{A^2+B^2}$ this is $C e^{-pt}\cos(\omega_1t-\gamma)$ for a phase $\gamma$. The two envelope curves are $-C e^{-pt}$ and $C e^{-pt}$: for all $t\ge0$,

$$|x(t)|\le C e^{-pt}.$$

The displacement tends to zero. Changing the phase alone does not change the envelope. Here $\omega_1$ is the angular frequency of the cosine factor, not of a periodic nonzero displacement.

## Depends on

- [Mass–spring–damper as a damped harmonic oscillator](../forced-damped-oscillator-and-resonance/mass-spring-damper.md)
- [Damping rate of the forced-oscillator convention](../forced-damped-oscillator-and-resonance/atlas-damping.md)
- [Frequency](../../../../Analysis/control-theory/feedback-stability-and-classical-design/frequency.md): with $\omega_0=\sqrt{k/m}$ and damping ratio $p/\omega_0$, this is the damped angular frequency $\omega_1$.
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Identities of planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): the cosine difference formula combines the two coefficients, with $A=C\cos\gamma$ and $B=C\sin\gamma$ when $C>0$. For $C=0$ the displacement is zero and no choice of phase is needed.
- [Decaying exponential tends to zero](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): the upper bound tends to zero because $p>0$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §2.4.3, underdamping discussion, Figure 2.4 and the angular pseudo-frequency footnote, pp. 101–102; §2.4.2, pp. 98–99, for combining the sine and cosine amplitudes into a phase; §2.2.3, Theorem 2.2.3, p. 88, for the nonreal-root solution form.
