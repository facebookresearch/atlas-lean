# Dagan–Daskalakis–Fishelson–Golowich and Peng–Rubinstein: distributional swap regret with polylogarithmic dependence on the number of actions

For every ε there is an online learner over N actions that plays a distribution each round and has average distributional swap regret at most ε against an adversary who sees that distribution, once the horizon is (log N)^{O(1/ε)}; players running it reach an ε-correlated equilibrium in that many rounds.

**Theorem (Dagan, Daskalakis, Fishelson and Golowich, 2024; Peng and Rubinstein, 2024).** Consider online learning with a finite action set $[N]$, $N \ge 1$, over $T$ rounds in the following full-information, distributional model: in each round $t$ the learner chooses a distribution $x^{(t)} \in \Delta([N])$; the adversary, after observing $x^{(t)}$ (and the whole history), chooses a reward vector $f^{(t)} \in [0, 1]^N$; the learner observes $f^{(t)}$ and earns $\langle f^{(t)}, x^{(t)} \rangle$. The (distributional) swap regret is computed from the played distributions, not from sampled actions:

$$
\mathrm{SwapRegret}(T) = \frac1T \max_{\pi : [N] \to [N]} \sum_{t=1}^{T} \sum_{i=1}^{N} x^{(t)}(i) \bigl( f^{(t)}(\pi(i)) - f^{(t)}(i) \bigr).
$$

For every $\varepsilon \in (0, 1)$ there is a learner, which runs instances of multiplicative weights deterministically, such that $\mathrm{SwapRegret}(T) \le \varepsilon$ against every such adversary and every $T \ge (\log(N)/\varepsilon^2)^{O(1/\varepsilon)}$ (Dagan et al.); Peng and Rubinstein independently obtain swap regret at most $\varepsilon$ per round after $(\log(N)/\varepsilon)^{O(1/\varepsilon)}$ rounds against the same strong adaptive adversary. The guarantee is deterministic: no expectation and no failure probability enter.

Consequence for games. In a finite game with $m$ players, action sets $A_j$ of size at most $N$ and payoffs $u_j \in [0, 1]$, suppose each player $j$ runs such a learner on the reward vectors $f_j^{(t)}(a) = \mathbb E_{a_{-j} \sim \prod_{k \ne j} x_k^{(t)}} u_j(a, a_{-j})$. Then the uniform mixture $D = \frac1T \sum_{t=1}^{T} \prod_j x_j^{(t)}$ of the $T$ product distributions played is an $\varepsilon$-correlated equilibrium: $\mathbb E_{a \sim D}[u_j(\phi(a_j), a_{-j})] \le \mathbb E_{a \sim D}[u_j(a)] + \varepsilon$ for every player $j$ and every map $\phi : A_j \to A_j$.

The distributional model is essential. If the learner must commit to a realized action and the adversary may react to it, then for $N = 2$ the adversary can always give reward $0$ to the realized action and $1$ to the other, and swapping each action to the other one shows that the average swap regret of the realized actions equals $1$. In the setting where a concrete (possibly random) action is played, Blum and Mansour proved a swap-regret lower bound of order $\sqrt{NT}$, so of order $N/\varepsilon^2$ rounds are needed there to reach average swap regret $\varepsilon$.

## Expansion

The algorithm of Dagan et al. (TreeSwap) arranges instances of an external-regret algorithm in a depth-$d$, $M$-ary tree, one leaf per round when $T = M^d$. At round $t$ it plays the uniform mixture of the current actions of the $d$ instances on the root-to-leaf path of $t$ (read off the base-$M$ digits of $t - 1$). The instance at depth $h$ is updated lazily: every $M^{d-h}$ rounds it receives the average of the reward vectors of that block, so each instance is updated $M$ times. Their main theorem states that for $M^{d-1} \le T \le M^d$ the swap regret is at most $R(M) + 3/d$, where $R(M)$ is the average external regret of the base algorithm after $M$ rounds. Multiplicative weights gives $R(M) = O(\sqrt{\log(N)/M})$, and choosing $M = \lceil \log(N)/\varepsilon^2 \rceil$ and $d \ge \lceil 1/\varepsilon \rceil$ gives swap regret $O(\varepsilon)$, which is $\varepsilon$ after rescaling. Peng and Rubinstein use a multi-scale variant of multiplicative weights with a similar block structure.

For the game consequence, fix player $j$ and $\phi$. Since $D$ is a mixture of product distributions and $f_j^{(t)}$ is player $j$'s expected reward against the others' round-$t$ distributions, $\mathbb E_D[u_j(\phi(a_j), a_{-j}) - u_j(a)] = \frac1T \sum_t \sum_a x_j^{(t)}(a) \bigl(f_j^{(t)}(\phi(a)) - f_j^{(t)}(a)\bigr)$, which is at most player $j$'s average swap regret, hence at most $\varepsilon$.

Key unstated prerequisites needed before this node is ready for formalization:

- Distributional swap regret for learners that play distributions, and the strong adaptive adversary who observes the current distribution.
- The external-regret guarantee $O(\sqrt{T \log N})$ of multiplicative weights against a strong adaptive adversary.
- The tree-structured, lazily updated composition of external-regret learners and the charging of a swap deviation to the instances along each root-to-leaf path.
- The identity expressing a correlated-equilibrium deviation gain under a mixture of product distributions as an average distributional swap regret.

## Depends on

- [Swap regret](external-and-swap-regret/swap-regret.md)
- [Correlated equilibrium](../correlated-equilibria/is-correlated-eq.md)

## Proof depends on

- [Swap regret](external-and-swap-regret/swap-regret.md)
- [Correlated equilibrium](../correlated-equilibria/is-correlated-eq.md)
- [Black-box reduction from swap to external regret](blum-mansour-swap-regret-bound/exists-stationary-play-swap-regret-le-ca.md)
- [No-swap-regret dynamics converge to correlated equilibria](no-swap-regret-dynamics-converge-to-correlated-equilibria.md)

## Sources

- Yuval Dagan, Constantinos Daskalakis, Maxwell Fishelson and Noah Golowich, "From External to Swap Regret 2.0: An Efficient Reduction for Large Action Spaces", *Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024)*, 2024, 1216–1222, [https://doi.org/10.1145/3618260.3649681](https://doi.org/10.1145/3618260.3649681) (main theorem, stated in the abstract).
- Yuval Dagan, Constantinos Daskalakis, Maxwell Fishelson and Noah Golowich, "From External to Swap Regret 2.0: An Efficient Reduction and Oblivious Adversary for Large Action Spaces", arXiv version, [https://arxiv.org/abs/2310.19786v4](https://arxiv.org/abs/2310.19786v4) (Definitions 2.2 and 2.4; Assumption 1 and Theorem 3.1 with Algorithm 1; Corollary 3.2; Sections 1.1 and 2.1 for the non-distributional lower bound of Blum and Mansour).
- Binghui Peng and Aviad Rubinstein, "Fast Swap Regret Minimization and Applications to Approximate Correlated Equilibria", *Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024)*, 2024, 1223–1234, [https://doi.org/10.1145/3618260.3649691](https://doi.org/10.1145/3618260.3649691) (main theorem, stated in the abstract).
- Binghui Peng and Aviad Rubinstein, "Fast swap regret minimization and applications to approximate correlated equilibria", arXiv version, [https://arxiv.org/abs/2310.19647v2](https://arxiv.org/abs/2310.19647v2) (Theorem 1.1; Section 2.1 and Remark 2.1 for the model and the strong adaptive adversary; Definition 2.2).
