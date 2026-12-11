# Run measures and branch measures for tree acceptance

For a probabilistic tree automaton on a fixed input tree, distinguish the law of a random state-labeled run, the fair-coin measure on the branches of that run, and the chain that samples a transition and then one child. A proof expansion should identify the almost-sure qualitative acceptance test in these two descriptions (§2.7). For the lift that copies a sampled word state to both children, it should also identify the branch test with almost-sure word acceptance along the input branch (Lemma 4.3).

## Depends on

- [Almost-sure qualitative co-Büchi acceptance of a probabilistic tree automaton](probabilistic-tree-language.md)
- [Almost-sure co-Büchi acceptance of an infinite word](almost-sure-word-language.md)
- [Two probabilistic tree lifts of a simple word automaton](tree-lifts.md)
- [Bernoulli product measure on configuration space](../../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)

## Proof depends on

None.

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2.7 and Lemma 4.3 (citing Carayol, Haddad and Serre, Propositions 45 and 43, respectively).
- A. Carayol, A. Haddad and O. Serre, “Randomization in Automata on Infinite Trees”, [*ACM Transactions on Computational Logic* 15(3), Article 24 (2014)](https://doi.org/10.1145/2629336).
