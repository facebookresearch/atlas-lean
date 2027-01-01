# Tanaka's formula for Brownian motion at a fixed level

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space and $B$ a real $(\mathcal F_t)$-Brownian motion: adapted, with continuous paths, and each increment $B_t-B_s$ ($s\le t$) independent of $\mathcal F_s$ with law $\mathcal N(0,t-s)$. Let $a\in\mathbb R$ and let $\operatorname{sgn}(x)=1$ for $x>0$ and $-1$ for $x\le0$. Define

$$L^a_t=|B_t-a|-|B_0-a|-\int_0^t\operatorname{sgn}(B_s-a)\,dB_s,\qquad t\ge0 .$$

Then, almost surely, $t\mapsto L^a_t$ is continuous and nondecreasing, $L^a_0=0$, and $L^a$ increases only on the set $\{s:B_s=a\}$, in the sense that

$$\int_0^\infty\mathbf 1_{\{B_s\ne a\}}\,dL^a_s=0 .$$

The value of $\operatorname{sgn}(0)$ does not matter, since $\int_0^t\mathbf 1_{\{B_s=a\}}\,ds=0$ almost surely. The occupation-density formula and the joint continuity of $(a,t)\mapsto L^a_t$ are not part of this statement.

## Proof depends on

- [Itô's formula for Itô processes with locally integrable coefficients](ito-formula-for-ito-processes-time-dependent-loc.md)
- [Expected occupation of thin bands and simultaneous finite time horizons](expected-occupation-of-thin-bands-and-simultaneous-finite-time-horizons.md) for zero time at the fixed level
- [Difference isometry](../it-integral/ito-integral-isometry-sub.md)
- [Continuous modification of the Itô integral](../it-integral/ito-integral-continuous-modification.md)

## Expansion

- Uniform approximation of $|x-a|$ by convex $C^2$ functions with slopes bounded in absolute value by one, convergence of the slopes off $a$ to $\operatorname{sgn}(x-a)$, and nonnegative second derivatives supported in shrinking neighborhoods of $a$.
- Convergence of the stochastic integrals of the slopes to the sign integral, uniformly on compact time intervals in probability.
- Continuity and monotonicity of the limiting process $L^a$.
- Support of the Stieltjes measure $dL^a$ on the level set $\{s:B_s=a\}$.

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), <https://link.springer.com/book/10.1007/978-3-662-06400-9>, local times (statement and proof).
