# Stable safe profiles of the simulation game follow the counter updates

Let $\mathcal M$ be a deterministic two-counter machine in which the target state of every zero test has at most one outgoing transition, and let $(\mathcal G_{\mathcal M}, v_0)$ be its [simulation game](two-counter-simulation-game.md), with gadgets $S^t_{\gamma, q}$, $I^t_q$ and $C^t_{\gamma, j}$, entry vertices $v^t_{\gamma, q}$ and grey vertices as there, and with the probability measures $\Pr^{\sigma}_{v_0}$ of [stochastic multiplayer games](stochastic-multiplayer-games-and-the-constrained.md).

- A strategy profile $\sigma$ of $(\mathcal G_{\mathcal M}, v_0)$ is *safe* if, after each history $x v$ consistent with $\sigma$ that ends in a vertex $v$ of a gadget $I^t_q$, the strategy of player 1 moves to one successor with probability $1$.
- Let $\sigma$ be a safe profile such that player 0 wins with probability $1$ under $\sigma$. The histories consistent with $\sigma$ that end in a vertex of the form $v^t_{\gamma, q}$ form a single infinite chain $x_0 v_0 \prec x_1 v_1 \prec x_2 v_2 \prec \cdots$ under the prefix order, with $x_0$ empty. Let $q_n$ and $\gamma_n$ be the state and the instruction with $v_n \in \{v^0_{\gamma_n, q_n}, v^1_{\gamma_n, q_n}\}$.
- For $j \in \{1, 2\}$ and $n \in \mathbb N$, let $a^n_j$ be the probability under $\Pr^{\sigma}_{v_0}$ that player $A^{n \bmod 2}_j$ wins, conditioned on the plays extending $x_n v_n$. The profile $\sigma$ is *stable* if $a^n_j = 1/3$ for every $j \in \{1, 2\}$ and every $n \in \mathbb N$.
- After $x_n v_n$ the play enters the gadget $C^{n \bmod 2}_{\gamma_n, j}$ with probability $1/4$; let $c^n_j \in [0, 1]$ be the probability of then reaching a grey vertex.

**Lemma (Ummels and Wojtczak).** Suppose that $\sigma$ is a safe profile of $(\mathcal G_{\mathcal M}, v_0)$ and that player 0 wins with probability $1$ under $\sigma$. Stability of $\sigma$ is equivalent to the condition that, for every $j \in \{1, 2\}$ and every $n \in \mathbb N$,

$$
c^{n+1}_j =
\begin{cases}
c^n_j / 2 & \text{if } \gamma_{n+1} = \mathrm{inc}(j), \\
2 c^n_j & \text{if } \gamma_{n+1} = \mathrm{dec}(j), \\
c^n_j = 1 & \text{if } \gamma_{n+1} = \mathrm{zero}(j), \\
c^n_j & \text{otherwise}.
\end{cases}
$$

In the case $\gamma_{n+1} = \mathrm{zero}(j)$ the condition is that $c^{n+1}_j$ and $c^n_j$ both equal $1$.

## Remarks

The source's claims beyond the statement above. For each $j$ and $n$, $a^n_j = 1/2 - b^n_j$, where $b^n_j$ is the conditional probability that player $B^{n \bmod 2}_j$ wins, so that stability also means $b^n_j = 1/6$ for all $j$ and $n$; and $c^n_j = 1$ whenever $\gamma_n$ is $\mathrm{zero}(j)$ or $\mathrm{init}$, so that $c^0_1 = c^0_2 = 1$ (Section 4.3, pp. 27–29).

## Depends on

- [The game simulating a two-counter machine](two-counter-simulation-game.md)
- [Stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md)

## Proof depends on

None.

## Sources

- M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer games*, Logical Methods in Computer Science 7(3), paper 20, 2011, doi:[10.2168/LMCS-7(3:20)2011](https://doi.org/10.2168/LMCS-7(3:20)2011); read as arXiv:1109.4017v2, <https://arxiv.org/abs/1109.4017v2>, which is the published version: safe and stable profiles and the numbers $a^n_j$, $b^n_j$ and $c^n_j$ (Section 4.3, pp. 27–29), and Lemma 4.10 with its proof and the claim before it (p. 29).
