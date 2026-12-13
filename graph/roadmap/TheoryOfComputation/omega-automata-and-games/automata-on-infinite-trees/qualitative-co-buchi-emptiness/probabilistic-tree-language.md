# Almost-sure qualitative co-Büchi acceptance of a probabilistic tree automaton

A probabilistic tree automaton on a finite alphabet $\Sigma$ has a finite state set $Q$, an initial state $q_{\mathrm{in}}$, and for each $(p,a)\in Q\times\Sigma$ a distribution $K(p,a)$ on **ordered pairs** in $Q\times Q$. For a labeled tree $t:\{0,1\}^*\to\Sigma$, start the branch chain at $(q_{\mathrm{in}},\varepsilon)$. At $(p,u)$ sample $(r,s)$ from $K(p,t(u))$, then independently choose $(r,u0)$ or $(s,u1)$ with probability $1/2$ each.

For $F\subseteq Q$, let $L_{\mathrm p}(K,F)$ be the set of trees on which this chain visits states whose first coordinate belongs to $F$ only finitely often with probability one. Here the notation leaves the fixed state set and initial state implicit.

## Depends on

- [Tree automata on infinite trees](../tree-automata-on-infinite-trees.md)
- [Bernoulli product measure on configuration space](../../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)
- [Markov chain path measure](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)

## Proof depends on

None.

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2.7 (transition distribution, branch chain and almost-sure qualitative language).
