# Lattice contact process with a binary background

Fix an integer $d\ge1$ and positive reals $\gamma,\delta_0,\delta_1$ with $\delta_1\le\delta_0$. On $\mathbb Z^d$, the joint process $(B_t,C_t)$ records a binary background $B_t$ and a set of occupied vertices $C_t$. For $p\in[0,1]$, the background coordinates are independent two-state chains with jump rates $0\to1$ equal to $\gamma p$ and $1\to0$ equal to $\gamma(1-p)$. An occupied vertex $x$ leaves $C_t$ at rate $\delta_{B_t(x)}$, and a vacant vertex enters $C_t$ at a rate equal to its number of occupied nearest neighbours. If $C_t$ becomes empty, that coordinate stays empty; the background continues to evolve.

Write $\pi_q$ for the product Bernoulli-$q$ law on background configurations, including the deterministic cases $q=0$ and $q=1$. The probability law $\mathbb P_p^{\pi_q,A}$ starts from $B_0\sim\pi_q$ and the deterministic occupied set $C_0=A$. Define the survival probability and the critical background parameter by

$$
S_p(q,A)=\mathbb P_p^{\pi_q,A}\bigl(C_t\ne\varnothing\text{ for all }t\ge0\bigr),\qquad
p_c=\inf\{p\in[0,1]:S_p(p,\{0\})>0\}.
$$

Here $0$ in $\{0\}$ is the lattice origin, and the infimum is assigned the value $1$ if the set is empty.

## Proof depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md), for the construction of the joint process in Section 2.

## Sources

- J. E. Steif and M. Warfheimer, [*The critical contact process in a randomly evolving environment dies out*](https://alea.impa.br/articles/v4/04-16.pdf), *ALEA* 4 (2008), 337–357, pp. 338–339 for the transition rates, product-background initial laws and critical parameter, and Section 2 for the construction.
