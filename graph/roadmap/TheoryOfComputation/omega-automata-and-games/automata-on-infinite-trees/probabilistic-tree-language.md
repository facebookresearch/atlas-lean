# Almost-sure qualitative co-Büchi language of a probabilistic tree automaton

For a finite alphabet $\Sigma$, a probabilistic tree automaton $B=(Q,q_0,\eta)$ has a finite state set
$Q$, an initial state $q_0\in Q$ and a distribution $\eta(p,a)$ on ordered pairs in $Q\times Q$ for
each $p\in Q$ and $a\in\Sigma$. Fix $F\subseteq Q$.

On a tree $t:\{0,1\}^*\to\Sigma$, start a Markov chain on $Q\times\{0,1\}^*$ at $(q_0,\varepsilon)$.
At $(p,u)$ draw $(r,s)$ according to $\eta(p,t(u))$. Given the pair, move to $(r,u0)$ or $(s,u1)$
with probability $1/2$ each.

Write $L_{\mathrm{prob}}(B,F)$ for the set of trees $t$ on which this chain visits
$F\times\{0,1\}^*$ only finitely often with probability $1$.

## Depends on

- [Labelled infinite binary trees](infinite-tree-automata-model/tree.md)
- [Markov chain path measure](../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)

## Proof depends on

None.

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2, §2, p. 5
  (trees, distributions and path measure), and §2.7, p. 12 (the chain and its acceptance condition).
