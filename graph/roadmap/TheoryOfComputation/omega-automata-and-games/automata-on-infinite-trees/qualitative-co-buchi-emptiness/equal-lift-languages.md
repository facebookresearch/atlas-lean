# The two probabilistic tree lifts have the same qualitative language

For a simple probabilistic word automaton $A$ and any set $F$ of its states, the diagonal and randomly ordered lifts $A_1$ and $A_2$ accept the same trees under almost-sure qualitative co-Büchi semantics:

$$
L_{\mathrm p}(A_2,F)=L_{\mathrm p}(A_1,F).
$$

In the proof of Lemma 4.4, both branch chains have the same initial state and the same transition law. At a node $u$ with word successors $r,s$, it puts weight $1/4$ on each of the four terms $(r,u0),(r,u1),(s,u0),(s,u1)$, adding weights for coincident terms. The distributions on *pairs of siblings* need not be equal.

## Depends on

- [Two probabilistic tree lifts of a simple word automaton](tree-lifts.md)
- [Almost-sure qualitative co-Büchi acceptance of a probabilistic tree automaton](probabilistic-tree-language.md)

## Proof depends on

None.

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §4, calculation after Lemma 4.3 and Lemma 4.4.
