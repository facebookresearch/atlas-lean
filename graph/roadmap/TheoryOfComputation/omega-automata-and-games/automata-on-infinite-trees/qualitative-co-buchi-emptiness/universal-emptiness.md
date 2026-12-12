# Emptiness of universal qualitative co-Büchi tree automata is undecidable

Given a finite tree automaton $A=(Q,q_{\mathrm{in}},\Delta)$ on a finite alphabet $\Sigma$ and a set $F\subseteq Q$, there is no algorithm to decide whether its universal qualitative co-Büchi language is empty. Nonemptiness means that there is a labeled infinite binary tree $t$ such that, for every run on $t$, almost every branch of that run visits $F$ only finitely often. “Almost every” uses the fair-coin measure on branches; the null set may depend on the run.

## Depends on

- [Universal qualitative co-Büchi acceptance of a tree](universal-tree-language.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Almost-sure co-Büchi emptiness for simple word automata is undecidable](word-emptiness.md)
- [The word-to-tree direction on level-constant inputs](level-constant-inputs.md)
- [Acceptance by the diagonal lift is a branchwise word test](diagonal-lift.md)
- [The two probabilistic tree lifts have the same qualitative language](equal-lift-languages.md)
- [Run measures and branch measures for tree acceptance](run-and-branch-measures.md)

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2.5 and Theorem 4.2 with its proof.
