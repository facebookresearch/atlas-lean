# The separator construction for almost-sure word emptiness

To reduce finite-word value 1 to almost-sure co-Büchi emptiness, Proposition 4.1 uses a fresh separator and tests an infinite sequence of finite blocks. The proof compares the probability of failing at each separator with the finite block’s probability of ending outside the final states. An expansion should specify the reset transitions, including consecutive separators, and the initial choice between the block test and the separator monitor. It must distinguish a formatted input from an arbitrary infinite word.

## Depends on

- [Simple probabilistic word automata](simple-word-transitions.md)
- [Almost-sure co-Büchi acceptance of an infinite word](almost-sure-word-language.md)
- [Probabilistic automata and cut-point languages](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

- [Almost-sure co-Büchi test for infinitely many separators](separator-monitor.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Second Borel–Cantelli lemma for independent measurable sets](../../../../Probability/foundations/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md)

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), Example 2.6 and the proof of Proposition 4.1 (independent block failures and the two Borel–Cantelli lemmas).
