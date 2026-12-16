# Morris-Rob-Shin p-dominance and belief potential

In incomplete-information games, a p-dominant action profile spreads by contagion from states where it is dominant to every state, and becomes the unique rationalizable outcome, whenever p lies below the belief potential of the information system.

**Setting.** Two players $i\in\{1,2\}$; a countable state space $\Omega$ with prior $P$; partitions $Q_1,Q_2$ with cells of positive probability. For $p\in[0,1]$, a player $i$ and a nonempty union $E$ of $Q_i$-cells, let $F_i^0=E$, $F_{-i}^0=\emptyset$, and for $k\ge 0$ and $\ell\in\{1,2\}$

$$
F_\ell^{k+1}=F_\ell^k\cup\{\omega\in\Omega:P(F_{-\ell}^k\mid Q_\ell(\omega))\ge p\}.
$$

The system is $p$-contagious if for every such $i$ and $E$ the unions $\bigcup_kF_1^k$ and $\bigcup_kF_2^k$ both equal $\Omega$; its belief potential $\sigma$ is the supremum of $p$ for which it is $p$-contagious. A finite game $g$ with a strictly $(p_1,p_2)$-dominant profile $a^*$ is embedded as follows: on a nonempty union $D$ of $Q_i$-cells for some $i$, player $i$'s payoff is altered so that $a_i^*$ is strictly dominant. The other player's payoff equals $g_{-i}$ everywhere, and player $i$'s payoff equals $g_i$ outside $D$.

**Theorem (Morris-Rob-Shin 1995).** If $a^*$ is a strictly [p-dominant equilibrium](p-dominant-equilibrium.md) of $g$ with $\max\{p_1,p_2\}<\sigma$, then at every state of $\Omega$ the profile $a^*$ is the unique rationalizable action profile.

## Depends on

- [p-dominant equilibrium](p-dominant-equilibrium.md)
- [Common p-belief](common-p-belief.md)

## Proof depends on

None.

## Expansion

- Fix $p$ with $\max\{p_1,p_2\}<p<\sigma$ at which the system is $p$-contagious, and run the contagion from $E=D$.
- Induction on $k$: at states of $F_\ell^k$ the only rationalizable action of player $\ell$ is $a_\ell^*$, since types in $F_\ell^{k+1}$ assign probability at least $p>p_\ell$ to the opponent playing $a_{-\ell}^*$.
- Strict $p$-dominance makes $a_\ell^*$ the unique best reply to every such belief, and contagiousness exhausts $\Omega$.

## Sources

- Morris, S., Rob, R., and Shin, H. S. (1995). p-Dominance and belief potential. Econometrica 63, 145-157. [doi:10.2307/2951700](https://doi.org/10.2307/2951700)
