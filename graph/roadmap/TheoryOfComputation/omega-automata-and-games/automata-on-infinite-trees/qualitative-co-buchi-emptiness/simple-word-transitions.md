# Simple probabilistic word automata

Fix a finite alphabet $\Sigma$. A probabilistic word automaton has a finite state set $Q$, an initial state $q_{\mathrm{in}}\in Q$, and a distribution $\delta(p,a)$ on $Q$ for each state $p$ and letter $a$. It is **simple** if, for every $(p,a)$, there are states $r,s\in Q$ such that the next state is $r$ or $s$ according to a fair coin. The two states need not be distinct: if $r=s$, the next state is $r$ with probability one.

## Depends on

- [Probabilistic automata and cut-point languages](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2 (distributions) and §2.3 (simplicity).
- H. Gimbert and Y. Oualhadj, “Probabilistic Automata on Finite Words: Decidable and Undecidable Problems”, ICALP 2010, pp. 527–538; [author version](https://hal.science/hal-00456538v2), Definition 2.
