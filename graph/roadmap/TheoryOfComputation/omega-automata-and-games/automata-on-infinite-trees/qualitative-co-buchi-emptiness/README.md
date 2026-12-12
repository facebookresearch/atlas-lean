# Universal co-Büchi tree automata with qualitative semantics

A universal tree automaton accepts a tree if every run is accepting. Under qualitative co-Büchi semantics, a run may have branches that see a designated set of states infinitely often: those branches must have fair-coin measure zero. No algorithm decides whether a finite automaton accepts any tree under these quantifiers.

## The reduction

Berthon and coauthors start from Gimbert and Oualhadj’s value-1 problem for **simple** finite-word automata. Proposition 4.1 turns it into almost-sure co-Büchi emptiness on infinite words. In Theorem 4.2 a word transition that chooses fairly between $r$ and $s$ becomes a universal tree transition that permits either ordering of those children. An accepted word supplies a tree labeled by that word level by level. In the other direction the accepted tree need not be level-constant: its universal acceptance implies almost-sure acceptance by the randomly ordered lift. By Lemmas 4.4 and 4.3, almost every branch then spells an almost-surely accepted word.

The Büchi case behaves differently: qualitative emptiness for alternating Büchi tree automata, including the nondeterministic case, is decidable in exponential time (Theorem 3.7). Theorem 4.2 also yields undecidability of the monadic second-order theory of the infinite binary tree with the path-measure quantifier (Theorem 5.1), and of emptiness for alternating tree automata with non-zero semantics (Theorem 5.2). The path-measure quantifier requires that a measurable set of branches of measure one satisfy its formula.

## Statements and proof steps

- [Emptiness of universal qualitative co-Büchi tree automata is undecidable](universal-emptiness.md)
- [Universal qualitative co-Büchi acceptance of a tree](universal-tree-language.md)
- [Simple probabilistic word automata](simple-word-transitions.md)
- [The value-1 problem for simple word automata is undecidable](simple-value-one.md)
- [From a strict cut-point to value 1 for simple automata](finite-word-reduction.md)
- [Almost-sure co-Büchi acceptance of an infinite word](almost-sure-word-language.md)
- [Almost-sure co-Büchi emptiness for simple word automata is undecidable](word-emptiness.md)
- [Almost-sure co-Büchi test for infinitely many separators](separator-monitor.md)
- [The separator construction for almost-sure word emptiness](separator-reduction.md)
- [Almost-sure qualitative co-Büchi acceptance of a probabilistic tree automaton](probabilistic-tree-language.md)
- [Two probabilistic tree lifts of a simple word automaton](tree-lifts.md)
- [Acceptance by the diagonal lift is a branchwise word test](diagonal-lift.md)
- [The two probabilistic tree lifts have the same qualitative language](equal-lift-languages.md)
- [Run measures and branch measures for tree acceptance](run-and-branch-measures.md)
- [The word-to-tree direction on level-constant inputs](level-constant-inputs.md)

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §§2.3–2.7, Theorems 2.5, 3.7, 4.2, 5.1 and 5.2, Proposition 4.1 and Lemmas 4.3–4.4.
