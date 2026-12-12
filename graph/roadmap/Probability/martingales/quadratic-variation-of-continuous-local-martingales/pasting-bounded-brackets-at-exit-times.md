# Pasting bounded brackets at exit times

Let $M$ be a real continuous local martingale with $M_0=0$ for a filtration satisfying the usual conditions. For $n\ge1$ set $\tau_n=\inf\{t\ge0:|M_t|\ge n\}$, with $\inf\varnothing=\infty$, and let $A^n$ be the bracket of the bounded martingale $M^{\tau_n}$. For $m\ge n$ the stopped process $(A^m)^{\tau_n}$ is indistinguishable from $A^n$. Consequently there is a continuous adapted nondecreasing process $A$, starting at zero, such that $A_{t\wedge\tau_n}=A_t^n$ for all $t$ and $n$ almost surely. The same exit times localize $M^2-A$ to true martingales.

## Depends on

- [Local martingales and localization](local-martingales-and-localization.md)
- [The bracket of a bounded continuous martingale](bracket-of-a-bounded-continuous-martingale.md)

## Proof depends on

- [Optional stopping in continuous time](../optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [A continuous local martingale of finite variation is constant](finite-variation-local-martingale-is-constant.md)

## Sources

- D. Chua, [*Stochastic Calculus and Applications*, §2.4, Quadratic variation](https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4), exit-time construction for a continuous local martingale and the stopping identity following the proof.
- M. Cornec and B. Milch, [*Quadratic Variation, Continued*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture24.pdf), Berkeley Stat 205B, Lecture 24 (2003), Theorem 24.2, localization step on p. 24-2.
