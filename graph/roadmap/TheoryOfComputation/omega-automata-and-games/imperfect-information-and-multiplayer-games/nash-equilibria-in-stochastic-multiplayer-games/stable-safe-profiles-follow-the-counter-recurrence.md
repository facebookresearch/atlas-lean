# Stable safe strategy profiles of the game of a two-counter machine follow the counter recurrence

Let $(\mathcal{G}, s_0)$ be [the game of a two-counter machine](the-game-of-a-two-counter-machine.md) and let $\sigma$ be a [safe](nash-equilibria-with-payoff-zero-for-player-0-are-safe.md) strategy profile in which player $0$ receives expected payoff $0$.

Let $x_0 s_0 \prec x_1 s_1 \prec x_2 s_2 \prec \cdots$ (with $x_0 = \varepsilon$) be the unique sequence, ordered by the prefix order, of all histories $xs$ consistent with $\sigma$ that end in a state $s$ of the form $s^t_{\gamma,q}$, the first state of a gadget $S^t_{\gamma,q}$. This sequence is infinite because $\sigma$ is safe and player $0$ receives expected payoff $0$. Let $q_0, q_1, \dots$ and $\gamma_0, \gamma_1, \dots$ be the corresponding states and instructions, so that $s_n = s^{n \bmod 2}_{\gamma_n,q_n}$ for every $n \in \mathbb{N}$. For $j \in \{1, 2\}$ and $n \in \mathbb{N}$ define two conditional expectations of the limit-average payoffs $\varphi$ of the players $A^{n \bmod 2}_j$ and $B^{n \bmod 2}_j$,

$$
a^n_j = \mathbb{E}^\sigma_{s_0}\bigl(\varphi_{A^{n \bmod 2}_j} \mid x_n s_n \cdot S^\omega\bigr), \qquad b^n_j = \mathbb{E}^\sigma_{s_0}\bigl(\varphi_{B^{n \bmod 2}_j} \mid x_n s_n \cdot S^\omega\bigr),
$$

where $x_n s_n \cdot S^\omega$ is the set of plays that extend the history $x_n s_n$. Then $a^n_j + b^n_j = 2$ for all $n$ and $j$. The profile $\sigma$ is *stable* if $a^n_j = 1$, or equivalently $b^n_j = 1$, for each $j \in \{1, 2\}$ and each $n \in \mathbb{N}$.

For $j \in \{1, 2\}$ and $n \in \mathbb{N}$ let $c^n_j \in [0, 1]$ be the following number: after the history $x_n s_n$, with probability $\tfrac14$ the play proceeds to the state controlled by player $0$ in the counter gadget $C^{n \bmod 2}_{\gamma_n,j}$, and $c^n_j$ is the probability that player $0$ plays from there to the grey terminal state. Then $c^n_j = 1$ if $\gamma_n = \mathrm{zero}(j)$ or $\gamma_n = \mathrm{init}$; in particular $c^0_1 = c^0_2 = 1$.

**Lemma.** The profile $\sigma$ is stable if and only if, for each $j \in \{1, 2\}$ and for all $n \in \mathbb{N}$,

$$
c^{n+1}_j = \begin{cases} \tfrac12 \, c^n_j & \text{if } \gamma_{n+1} = \mathrm{inc}(j), \\ 2\, c^n_j & \text{if } \gamma_{n+1} = \mathrm{dec}(j), \\ c^n_j = 1 & \text{if } \gamma_{n+1} = \mathrm{zero}(j), \\ c^n_j & \text{otherwise.} \end{cases} \tag{1}
$$

## Proof

*The sum $a^n_j + b^n_j$.* At every terminal state of the counter gadgets $C^t_{\gamma,j}$ and $C^{1-t}_{\gamma,j}$ the rewards of $A^t_j$ and $B^t_j$ sum up to $4$, and given the history $x_n s_n$ the probability of reaching such a terminal state is $\sum_{k \in \mathbb{N}} 2^{-k} \cdot \tfrac14 = \tfrac12$. Hence $a^n_j + b^n_j = 2$.

*A reformulation.* Let $p^n_j$ be the expectation of $\varphi_{A^{n \bmod 2}_j}$ over the plays that extend $x_n s_n$ but do not extend $x_{n+2} s_{n+2}$, given $x_n s_n$, that is, $p^n_j = \mathbb{E}^\sigma_{s_0}\bigl(\varphi_{A^{n \bmod 2}_j} \cdot \mathbf{1}[x_n s_n \cdot S^\omega \setminus x_{n+2} s_{n+2} \cdot S^\omega] \mid x_n s_n \cdot S^\omega\bigr)$ (the source writes this as a conditional expectation given the set of such plays). The history $x_{n+2} s_{n+2}$ is reached from $x_n s_n$ with probability $\tfrac14$, so $a^n_j = p^n_j + \tfrac14 a^{n+2}_j$. We claim that $a^n_j = 1$ for all $n$ if and only if $p^n_j = \tfrac34$ for all $n$. If $a^n_j = 1$ for all $n$, then $1 = p^n_j + \tfrac14$, so $p^n_j = \tfrac34$. Conversely, if $p^n_j = \tfrac34$ for all $n$, then $a^{n+2}_j = 4 a^n_j - 3$; since $0 \le a^n_j \le 4$ for all $n$ (the minimum and maximum rewards of the player $A^{n \bmod 2}_j$), the only values of $a^0_j$ and $a^1_j$ keeping all $a^n_j$ in $[0, 4]$ are $a^0_j = a^1_j = 1$, hence $a^n_j = 1$ for all $n$.

*The equivalence.* By the claim it suffices to show that $p^n_j = \tfrac34$ for all $n$ if and only if (1) holds. Let $t = n \bmod 2$. The number $p^n_j$ is a weighted sum, with the weights $\tfrac14$ and $\tfrac18$ of reaching the two gadgets, of the expected payoff of $A^t_j$ inside $C^t_{\gamma_n,j}$, which does not depend on $\gamma_n$, and the expected payoff of $A^t_j$ inside $C^{1-t}_{\gamma_{n+1},j}$, which depends on $\gamma_{n+1}$. If $\gamma_{n+1} = \mathrm{inc}(j)$, then

$$
p^n_j = \tfrac14 \bigl( c^n_j \cdot 2 + (1 - c^n_j) \cdot 3 \bigr) + \tfrac18 \, c^{n+1}_j \cdot 4 = \tfrac34 - \tfrac14 c^n_j + \tfrac12 c^{n+1}_j,
$$

which equals $\tfrac34$ if and only if $c^{n+1}_j = \tfrac12 c^n_j$. For the other values of $\gamma_{n+1}$ the argument is similar. $\square$

## Depends on

- [The game of a two-counter machine](the-game-of-a-two-counter-machine.md)
- [Nash equilibria with payoff $0$ for player $0$ in the game of a two-counter machine are safe](nash-equilibria-with-payoff-zero-for-player-0-are-safe.md)

## Sources

- M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in limit-average games", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, pp. 482–496, Springer, 2011, doi:10.1007/978-3-642-23217-6_32; Section 7 of the version arXiv:1109.6220v1: the definitions of $a^n_j$, $b^n_j$, stability and $c^n_j$ (pp. 23–25), and Lemma 23 with its proof (pp. 25–26).
