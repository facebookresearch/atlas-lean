# Cripps-Mailath-Samuelson impermanent reputations

Under imperfect public monitoring, reputations for playing a commitment action that is not a stage-game equilibrium action disappear in the long run: the short-run players eventually learn that the long-run player is normal.

**Setting.** A long-run player 1 with finite actions $A_1$ and discount factor $\delta\in(0,1)$ faces short-run players 2 with finite actions $A_2$. After each period a public signal $y$ from a finite set $Y$ is drawn with probability $\rho(y\mid a_1,a_2)$. Full support: $\rho(y\mid a)>0$ for all $y,a$. Identification: for each $a_2$, the vectors $\rho(\cdot\mid a_1,a_2)$, $a_1\in A_1$, are linearly independent. Player 1 is a commitment type always playing a fixed $\alpha_1^*\in\Delta(A_1)$ with prior probability $\mu_0\in(0,1)$, or else normal. Assume no short-run best reply $\alpha_2$ to $\alpha_1^*$ makes $\alpha_1^*$ a best reply of the normal type to $\alpha_2$ in the stage game. Let $\mu_t$ be the short-run players' posterior on the commitment type after $t$ periods.

**Theorem (Cripps-Mailath-Samuelson 2004).** In every Nash equilibrium,

$$
\mu_t\to 0\quad\text{almost surely under the distribution of play induced by the normal type}.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- If the posterior stayed bounded away from zero on a positive-probability event, short-run players would eventually expect $\alpha_1^*$ and best reply to it.
- Identification and full support imply that signals would then eventually distinguish the normal type's play from $\alpha_1^*$ unless the normal type plays close to $\alpha_1^*$.
- Because $\alpha_1^*$ is not a best reply to any short-run best reply to it, the normal type strictly gains by deviating, contradicting persistent mimicry.
- Martingale convergence of $\mu_t$ under the normal type's measure turns this contradiction into almost sure convergence to zero.

## Sources

- Cripps, M. W., Mailath, G. J., and Samuelson, L. (2004). Imperfect monitoring and impermanent reputations. Econometrica 72, 407-432. [doi:10.1111/j.1468-0262.2004.00496.x](https://doi.org/10.1111/j.1468-0262.2004.00496.x)
