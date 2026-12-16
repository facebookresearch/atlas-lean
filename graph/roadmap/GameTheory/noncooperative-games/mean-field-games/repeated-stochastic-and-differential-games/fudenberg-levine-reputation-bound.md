# Fudenberg-Levine reputation payoff bound

A patient long-run player facing short-run opponents who assign positive probability to her being committed to an action secures, in every Nash equilibrium, at least approximately the Stackelberg payoff of that action.

**Setting.** A finite stage game between a long-run player 1 with actions $A_1$ and a sequence of short-run players 2, one per period, with actions $A_2$ and payoffs $g_1,g_2$. Actions are perfectly observed. Player 1's type lies in a countable set containing a normal type $\omega_0$, with payoffs $g_1$ and discount factor $\delta\in(0,1)$, and a commitment type $\omega(a_1^*)$ that always plays the pure action $a_1^*$; the prior $\mu$ satisfies $\mu(\omega_0)>0$ and $\mu(\omega(a_1^*))>0$. Let $B(a_1)\subseteq A_2$ be the set of short-run best replies to $a_1$, and $v_1(\sigma,\delta)$ the normal type's normalized discounted payoff.

**Theorem (Fudenberg-Levine 1989).**

$$
\liminf_{\delta\to 1}\ \inf_{\sigma\in\mathrm{NE}(\delta)}v_1(\sigma,\delta)\ge\min_{a_2\in B(a_1^*)}g_1(a_1^*,a_2).
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- If the normal type always plays $a_1^*$, then in any period where short-run players do not best reply to $a_1^*$, they assign probability bounded away from one to $a_1^*$.
- Each such period multiplies the posterior on the commitment type by a factor bounded above $1$, so there are at most $K=\ln\mu(\omega(a_1^*))/\ln\pi$ such periods for a fixed $\pi<1$, uniformly in equilibrium.
- Deviating to $a_1^*$ forever therefore yields at least the Stackelberg payoff minus a loss of order $(1-\delta^K)$, which vanishes as $\delta\to 1$.

## Sources

- Fudenberg, D., and Levine, D. K. (1989). Reputation and equilibrium selection in games with a patient player. Econometrica 57, 759-778. [doi:10.2307/1913771](https://doi.org/10.2307/1913771)
