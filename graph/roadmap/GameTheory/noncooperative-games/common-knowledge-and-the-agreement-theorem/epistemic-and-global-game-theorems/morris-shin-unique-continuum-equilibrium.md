# Morris-Shin unique equilibrium in continuum global games

In a currency-attack coordination game with a continuum of speculators who observe the fundamental with small private noise, the multiplicity of the complete-information game disappears: there is a unique equilibrium, in threshold strategies, with an explicit cutoff.

**Setting.** A continuum $[0,1]$ of speculators. The fundamental $\theta$ is uniformly distributed on $[\underline{a},\overline{a}]$ with $\underline{a}<0$ and $\overline{a}>1$. Given $\theta$, speculator $i$ observes $x_i=\theta+\eta_i$ with $\eta_i$ independent and uniform on $[-\varepsilon,\varepsilon]$, $\varepsilon>0$. Each speculator attacks or not; an attack costs $t\in(0,1)$. If $\ell$ is the proportion attacking, the regime falls iff $\ell\ge\theta$; attackers then get $1-t$, and get $-t$ otherwise; not attacking gives $0$. This is the linear reduced form of the Morris-Shin model with diffuse prior information.

**Theorem (Morris-Shin 1998).** There is $\bar\varepsilon>0$ such that for every $\varepsilon\in(0,\bar\varepsilon)$ the game has an essentially unique equilibrium: every speculator attacks iff $x_i<x^*$, and the regime falls iff $\theta\le\theta^*$, where

$$
\theta^*=1-t,\qquad x^*=\theta^*+\varepsilon(1-2t).
$$

The equilibrium is the unique strategy profile surviving iterated deletion of strictly dominated strategies, up to behavior at the single signal $x^*$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Dominance regions: for $\theta<0$ the regime falls even without attacks, and for $\theta>1$ it never falls, so attacking is dominant for very low signals and not attacking for very high ones.
- Iterating best replies to threshold strategies from both ends produces increasing and decreasing sequences of cutoffs bounding all surviving strategies.
- Both sequences converge to the unique solution of the indifference condition: at $x^*$ the posterior probability of $\theta\le\theta^*$ equals $t$, and the attacking mass at $\theta^*$ equals $\theta^*$.

## Sources

- Morris, S., and Shin, H. S. (1998). Unique equilibrium in a model of self-fulfilling currency attacks. American Economic Review 88, 587-597. Related published comment on this paper: [Unique Equilibrium in a Model of Self-Fulfilling Currency Attacks: Comment (American Economic Review, 2000)](https://doi.org/10.1257/aer.90.1.316)
