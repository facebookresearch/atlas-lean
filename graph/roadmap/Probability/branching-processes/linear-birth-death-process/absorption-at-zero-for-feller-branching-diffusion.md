# Absorption at zero for Feller's branching diffusion

Let $\gamma>0$ and $x\ge0$. Pathwise uniqueness holds for $dX_t=\sqrt{\gamma X_t}\,dB_t$, $X_0=x$. With $Y=4X/\gamma$ this is the squared Bessel equation of dimension $0$, $dY_t=2\sqrt{Y_t}\,dB_t$, $Y_0=4x/\gamma$, which has a unique strong solution up to $\tau_0=\inf\{t\ge0:Y_t=0\}$. Almost surely $\tau_0<\infty$ and $Y_{\tau_0}=0$, and the squared Bessel process of dimension $0$ is this solution made absorbing at $0$: $Y_t=0$ for $t\ge\tau_0$.

## Expansion

Derived here, not stated by the cited sources: every continuous adapted solution of $dX_t=\sqrt{\gamma X_t^+}\,dB_t$, $X_0=x$, with $u^+=\max(u,0)$, satisfies $X_t=0$ for every $t\ge\tau_0$ almost surely on $\{\tau_0<\infty\}$, since the stopped process $X_{t\wedge\tau_0}$ solves the same equation and pathwise uniqueness applies.

## Depends on

- [Weak solutions of one-dimensional stochastic differential equations](../../stochastic-calculus/stochastic-differential-equations/gluing-two-weak-solutions-over-a-common-initial.md)

## Proof depends on

- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Localized Itô integral and integrals up to stopping times](../../stochastic-calculus/it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../../stochastic-calculus/stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)

## Sources

- D. A. Dawson, [*Introductory Lectures on Stochastic Population Systems*](https://arxiv.org/pdf/1705.03781), §4.3, p. 41: pathwise uniqueness for Feller's square-root SDE, here with drift $m=0$.
- J. Pitman and M. Winkel, *Squared Bessel processes of positive and negative dimension embedded in Brownian local times*, Electron. Commun. Probab. 23 (2018), no. 74, §1, [open text](https://arxiv.org/pdf/1804.07316), equations (1)–(2) and the paragraph following them: dimension zero has the absorbing continuation at the first hit of zero. Their normalization is $Y=4X/\gamma$.
