# From a strict cut-point to value 1 for simple automata

The proof of the restricted value-1 result starts with strict emptiness at cut-point $1/2$: does some finite word have final-state probability greater than $1/2$? An expansion should separate the undecidability of this problem for simple automata from the effective amplification that makes the target value equal to $1$ exactly on positive instances. In particular, it must account for the transition probabilities in the output, not just in the input.

## Depends on

- [Simple probabilistic word automata](simple-word-transitions.md)
- [Probabilistic automata and cut-point languages](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2.3, Theorem 2.5 and its attribution.
- H. Gimbert and Y. Oualhadj, “Probabilistic Automata on Finite Words: Decidable and Undecidable Problems”, ICALP 2010, pp. 527–538; [author version](https://hal.science/hal-00456538v2), §2.1 (Propositions 1–2 and Theorem 1), §3 (Theorem 4 and Proposition 6), and the proof of Theorem 4.
