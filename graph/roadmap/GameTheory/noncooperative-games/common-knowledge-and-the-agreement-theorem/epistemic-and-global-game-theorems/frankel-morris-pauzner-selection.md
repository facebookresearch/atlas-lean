# Frankel-Morris-Pauzner equilibrium selection in global games

In global games with strategic complementarities, many players and ordered actions, vanishing signal noise makes iterated dominance select a unique equilibrium of the underlying game, independent of the noise when a local potential maximizer exists.

**Setting.** Finite player set $I$; action sets $A_i=\{0,1,\dots,m_i\}$; payoffs $u_i(a,\theta)$ with $\theta\in\mathbb{R}$, continuous in $\theta$; strategic complementarities, so $u_i(a_i,a_{-i},\theta)-u_i(a_i',a_{-i},\theta)$ is nondecreasing in $a_{-i}$ for $a_i>a_i'$; state monotonicity, so these differences are increasing in $\theta$ at a rate bounded below by a positive constant; dominance regions, so action $0$ is strictly dominant for every $i$ for $\theta$ low enough and $m_i$ for $\theta$ high enough. In $G(\nu)$, $\theta$ has a continuous positive prior density and player $i$ observes $x_i=\theta+\nu\eta_i$ with independent noises $\eta_i$ having densities $f_i$ on $[-\tfrac12,\tfrac12]$, $\nu>0$.

**Theorem (Frankel-Morris-Pauzner 2003).** There is an increasing profile $s^*=(s_i^*)$, $s_i^*:\mathbb{R}\to A_i$, depending on $(f_i)$ but not on the prior, such that as $\nu\to 0$ every profile surviving iterated deletion of strictly dominated strategies in $G(\nu)$ converges to $s^*$ at all signals outside a finite set; $s^*(\theta)$ is a Nash equilibrium of the complete-information game $u(\cdot,\theta)$ at all but finitely many $\theta$. If $a^*$ is a strict local potential maximizer of $u(\cdot,\theta)$, meaning there are $v:A\to\mathbb{R}$ uniquely maximized at $a^*$ and weights $\mu_i>0$ with

$$
\mu_i\big[u_i(a_i,a_{-i},\theta)-u_i(a_i\mp 1,a_{-i},\theta)\big]\le v(a_i,a_{-i})-v(a_i\mp 1,a_{-i})\quad\text{for }a_i\gtrless a_i^*,
$$

then $s^*(\theta)=a^*$ for every choice of noise densities.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Complementarities and state monotonicity make the iterated-dominance bounds monotone, so the largest and smallest surviving profiles are increasing equilibria.
- A translation argument for small noise shows these extreme equilibria have asymptotically identical switching points, determined by the noise densities.
- At a switching point each player's belief over opponents' actions is pinned down by the noise, which with a local potential yields the potential maximizer regardless of the densities.

## Sources

- Frankel, D. M., Morris, S., and Pauzner, A. (2003). Equilibrium selection in global games with strategic complementarities. Journal of Economic Theory 108, 1-44. [doi:10.1016/s0022-0531(02)00018-2](https://doi.org/10.1016/s0022-0531(02)00018-2)
