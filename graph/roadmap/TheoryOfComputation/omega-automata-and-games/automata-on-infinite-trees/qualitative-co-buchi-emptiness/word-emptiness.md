# Almost-sure co-Büchi emptiness for simple word automata is undecidable

There is no algorithm that, given a finite simple probabilistic word automaton $A$ over a finite alphabet $\Sigma$ and a set $F$ of its states, decides whether its almost-sure co-Büchi language is empty. A witness to nonemptiness is a *single infinite word* $w\in\Sigma^\omega$ for which the probability of visiting $F$ only finitely often is one. The word does not depend on the sampled run.

## Depends on

- [Simple probabilistic word automata](simple-word-transitions.md)
- [Almost-sure co-Büchi acceptance of an infinite word](almost-sure-word-language.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The value-1 problem for simple word automata is undecidable](simple-value-one.md)
- [The separator construction for almost-sure word emptiness](separator-reduction.md)

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2.4 and Proposition 4.1.
