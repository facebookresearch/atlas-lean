# The word-to-tree direction on level-constant inputs

The forward direction of the word-to-tree reduction starts with an infinite word $w=w_0w_1\ldots$ almost surely accepted by a simple probabilistic co-Büchi word automaton. It reads $w$ on every branch of the tree $t_w(u)=w_{|u|}$. At a state with word successors $r,s$ the universal tree automaton permits either ordered pair $(r,s)$ or $(s,r)$.

An expansion should justify qualitative co-Büchi acceptance for **each fixed run** on $t_w$, covering both distinct successors and the deterministic case $r=s$. The required conclusion concerns the measure of branches visiting the designated states finitely often.

## Depends on

- [Simple probabilistic word automata](simple-word-transitions.md)
- [Almost-sure co-Büchi acceptance of an infinite word](almost-sure-word-language.md)
- [Universal qualitative co-Büchi acceptance of a tree](universal-tree-language.md)

## Proof depends on

None.

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2.3 (definition of simple, including coincident successors), §2.5 and the forward direction in the proof of Theorem 4.2.
