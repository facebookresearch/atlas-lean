# Dependence of angular pseudo-frequency on damping

Fix the mass $m>0$ and stiffness $k>0$ of a free oscillator and write $\omega_0=\sqrt{k/m}$. As the viscous damping coefficient $c$ varies through the underdamped range $0<c<2\sqrt{mk}$, the angular pseudo-frequency

$$\omega_1(c)=\sqrt{\omega_0^2-\left(\frac{c}{2m}\right)^2}$$

is strictly decreasing and satisfies $0<\omega_1(c)<\omega_0$. At the two ends of this range,

$$\lim_{c\downarrow0}\omega_1(c)=\omega_0,\qquad \lim_{c\uparrow2\sqrt{mk}}\omega_1(c)=0.$$

## Depends on

- [Mass–spring–damper as a damped harmonic oscillator](../forced-damped-oscillator-and-resonance/mass-spring-damper.md)
- [Natural angular frequency of the forced-oscillator convention](../forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Frequency](../../../../Analysis/control-theory/transfer-functions-and-feedback/feedback-stability-and-classical-design/frequency.md): this concerns the frequency of the free motion’s oscillatory factor, not an external drive frequency.
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Damping regimes of the mass–spring–damper](../forced-damped-oscillator-and-resonance/regime-iff.md): critical damping is the upper endpoint $c^2=4mk$.

## Expansion

- Prove that the real square root is strictly increasing on $[0, \infty)$ (The mathlib Community, 2026, `Real.strictMonoOn_sqrt`).
- Prove that the real square root is continuous on $\mathbb{R}$, in particular at $0$ (The mathlib Community, 2026, `Real.continuous_sqrt`).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §2.4.3, pp. 101–102: definition of $\omega_1$ after the complex roots on p. 101 and its change with damping on p. 102 immediately before §2.4.4.
- The mathlib Community, *Mathlib*, 2026, commit fc4f59e5, `Mathlib/Analysis/Real/Sqrt.lean`: [`Real.strictMonoOn_sqrt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L216) and [`Real.continuous_sqrt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L125).
