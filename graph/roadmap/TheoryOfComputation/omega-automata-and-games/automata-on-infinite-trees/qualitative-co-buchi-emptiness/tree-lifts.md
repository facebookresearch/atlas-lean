# Two probabilistic tree lifts of a simple word automaton

Let $A$ be a simple word automaton with finite state set $Q$, initial state $q_{\mathrm{in}}$ and finite alphabet $\Sigma$. The tree automata $A_1$ and $A_2$ keep these data. If the next word state at $(p,a)$ is chosen fairly from $r,s$, their transition distributions on ordered pairs of child states are as follows:

- $A_1$ chooses $(r,r)$ or $(s,s)$ with equal probability: the two children get the same sampled state.
- $A_2$ chooses $(r,s)$ or $(s,r)$ with equal probability: the two possible successor states are assigned in a randomly chosen order.

When $r=s$, both distributions put all their mass on $(r,r)$.

## Depends on

- [Simple probabilistic word automata](simple-word-transitions.md)
- [Almost-sure qualitative co-Büchi acceptance of a probabilistic tree automaton](probabilistic-tree-language.md)

## Proof depends on

None.

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2 (repeated atoms of a distribution) and §4, constructions immediately before Lemma 4.3.
