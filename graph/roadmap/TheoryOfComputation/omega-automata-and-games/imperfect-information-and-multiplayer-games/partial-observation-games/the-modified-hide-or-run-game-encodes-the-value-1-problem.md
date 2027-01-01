# Positive winning of the modified Hide-or-Run game encodes the value-1 problem

Let $\mathbb{G}$ be a [probabilistic automaton game](probabilistic-automaton-games-and-the-value-1-problem.md), with special action $\sharp$. The *modified Hide-or-Run game* $\mathbb{G}'_{HR}$ is the safety game, with imperfect information, built from the [Hide-or-Run game](the-hide-or-run-game.md) and two copies of $\mathbb{G}$ as follows. All its states are indistinguishable by Eve, so she is blind; its initial state is $s_{hide}$ and its final states are $s_{home}$ and $s_l$. Let $\mathbb{G}_r$ and $\mathbb{G}_h$ be two disjoint copies of $\mathbb{G}$ from which the two sink states reached by $\sharp$ are removed; the states of a copy from which $\sharp$ led to the final sink state in $\mathbb{G}$ are called black, and the other states white.

- In $s_{hide}$ the action of Eve has no impact. If Adam plays $r$ the game moves to the initial state of $\mathbb{G}_r$, if he plays $h$ it moves to the initial state of $\mathbb{G}_h$, and if he plays $\mathit{cheat}$ it moves to a new state $s_c$.
- In $\mathbb{G}_r$ and $\mathbb{G}_h$ the actions of Eve other than $\sharp$ act as in $\mathbb{G}$, and the action of Adam has no impact. The action $\sharp$ simulates the choices of Eve in the Hide-or-Run game: from a black state it behaves as Eve playing $w$ from $s_{hide}$ against Adam's choice, and from a white state as Eve playing $t$. That is, in $\mathbb{G}_r$, $\sharp$ leads from a black state to $s_{home}$ and from a white state to $s_{wet}$, and in $\mathbb{G}_h$ it leads from a black state to $s_{hide}$ and from a white state to $s_{home}$.
- From $s_c$, if Eve plays $\sharp$ the game moves to a non-final sink state $s_w$; if she plays any other letter, with probability $\tfrac12$ the game stays in $s_c$ and with probability $\tfrac12$ it moves to the final sink state $s_l$. Hence from $s_c$, if she never plays $\sharp$, the play almost surely ends in $s_l$.
- $s_{home}$ and $s_l$ are final sink states, and $s_{wet}$ and $s_w$ are non-final sink states.

**Theorem.** Eve positively wins the safety game $\mathbb{G}'_{HR}$, with pure observation-based strategies for both players, if and only if in $\mathbb{G}$ she has pure strategies winning with probability arbitrarily close to $1$, in the sense that for each $0 < \varepsilon < 1$ she has a pure strategy that wins with probability $p$ such that $1 - \varepsilon < p < 1$. The same holds for the coBüchi objective of the complement of the two final sinks $s_{home}$ and $s_l$ (only finitely many visits to them).

## Proof

Since Eve cannot distinguish any state of $\mathbb{G}'_{HR}$ and does not observe the actions of Adam, her strategy $\varphi$ is independent of Adam's choices.

If $\varphi$ plays $\sharp$ only finitely often, it cannot be positively winning: Adam plays, in $s_{hide}$, the action $h$ whenever Eve's strategy will still play $\sharp$ in the future, and $\mathit{cheat}$ if she will never play $\sharp$ in the future, and then he wins with probability $1$.

So consider strategies $\varphi$ that play $\sharp$ infinitely often. Such a $\varphi$ is described by a sequence $(\varphi_i)_{i \ge 1}$ of pure strategies for Eve in $\mathbb{G}$: she plays an arbitrary letter, then plays as $\varphi_1$ until playing $\sharp$, then an arbitrary letter, then as $\varphi_2$ until playing $\sharp$, and so on; the arbitrary letter is used when Adam chooses to move to $\mathbb{G}_r$, $\mathbb{G}_h$ or $s_c$.

($\Rightarrow$) Suppose $\varphi$ is positively winning. Let $p_i$ be the probability that Eve wins in $\mathbb{G}$ when playing according to $\varphi_i$. By the properties of the Hide-or-Run game, $\varphi$ is winning if and only if $0 < p_i < 1$ for every $i \ge 1$ and $\prod_i p_i > 0$. This implies that $(p_i)_{i \ge 1}$ converges to $1$, so the $\varphi_i$ are strategies as required.

($\Leftarrow$) Conversely, if Eve has such strategies, she can choose the $\varphi_i$ with $1 > p_i \ge 1 - \tfrac{1}{(i+1)^2}$, which ensures $0 < p_i < 1$ for every $i$ and $\prod_i p_i > 0$, since

$$\prod_{i \ge 1} \Bigl(1 - \frac{1}{(i+1)^2}\Bigr) = \lim_{m \to \infty} \prod_{i=1}^m \Bigl(1 - \frac{1}{(i+1)^2}\Bigr) = \lim_{m \to \infty} \frac{m + 2}{2m + 2} = \frac12 .$$

This family defines a strategy for Eve in $\mathbb{G}'_{HR}$. Again using the properties of the Hide-or-Run game, it positively wins against all strategies of Adam: either no outcome ever reaches $s_c$, in which case the Hide-or-Run game is simulated, or an outcome reaches $s_c$, and then it does so with positive probability and also reaches $s_w$ with positive probability.

For the coBüchi objective, note that the final states $s_{home}$ and $s_l$ are sink states, so a play visits them finitely often if and only if it never visits them, and the coBüchi and safety objectives coincide in $\mathbb{G}'_{HR}$. (This remark is derived here; the source states the theorem for both objectives.) $\square$

## Depends on

- [Probabilistic automaton games and the value-1 problem](probabilistic-automaton-games-and-the-value-1-problem.md)
- [The Hide-or-Run game](the-hide-or-run-game.md)
- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Pure strategies](plays-strategies-and-winning/pure-strategy.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Observation-based strategies of player 2](plays-strategies-and-winning/observation-based-2.md)
- [coBüchi objectives](plays-strategies-and-winning/co-buchi.md), here of the complement of the two final sinks
- [Positive winning](plays-strategies-and-winning/positive-winning.md)

## Proof depends on

- [The Hide-or-Run game](the-hide-or-run-game.md)

## Sources

- A. Carayol, C. Löding and O. Serre, "Pure strategies in imperfect information stochastic games", *Fundamenta Informaticae* 160(4):361–384, 2018, doi:10.3233/FI-2018-1687; read in arXiv:1506.09140v2, Section 3: the proof of Theorem 2 (pp. 6–8) and Figure 3 (the modified version of Hide-or-Run, p. 7), whose transitions I read from the figure.
