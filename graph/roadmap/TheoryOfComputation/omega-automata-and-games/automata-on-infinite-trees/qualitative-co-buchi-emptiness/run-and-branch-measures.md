# Run measures and branch measures for tree acceptance

For a probabilistic tree automaton on a fixed input tree, distinguish the law of a random state-labeled run, the fair-coin measure on the branches of that run, and the chain that samples a transition and then one child. A proof expansion should relate almost-sure qualitative acceptance in these descriptions (Berthon et al., §2.7).

For the diagonal lift, Carayol, Haddad and Serre separate three steps in the proof of Proposition 43:

1. Fix a branch $b$. Restricting a random tree run to $b$ gives the word-run law on the word read along $b$ (Claim 44, proved on cylinders). In particular, the probability $g(b)$ that this branch is accepting equals the word acceptance probability.
2. Proposition 42 expresses almost-sure qualitative acceptance by an integral equal to one. Tonelli's theorem interchanges the integrals of the acceptance indicator over runs and branches, giving $\int g(b)\,d\mu(b)$, where $\mu$ is the fair-coin branch measure.
3. Since $g$ is measurable with values in $[0,1]$ and $\mu$ is a probability measure, Lemma 40 says that this integral is one if and only if $g(b)=1$ for $\mu$-almost every branch $b$.

## Depends on

- [Almost-sure qualitative co-Büchi acceptance of a probabilistic tree automaton](probabilistic-tree-language.md)
- [Almost-sure co-Büchi acceptance of an infinite word](almost-sure-word-language.md)
- [Two probabilistic tree lifts of a simple word automaton](tree-lifts.md)
- [Bernoulli product measure on configuration space](../../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), §2.7 and Lemma 4.3 (citing Carayol, Haddad and Serre, Propositions 45 and 43, respectively).
- A. Carayol, A. Haddad and O. Serre, “Randomization in Automata on Infinite Trees”, [*ACM Transactions on Computational Logic* 15(3), Article 24 (2014)](https://doi.org/10.1145/2629336), [author version](https://inria.hal.science/hal-01260669v1/file/CHS13_ACM_ToCL.pdf), Lemma 40, Proposition 42, Proposition 43 and Claim 44 in its proof; Proposition 45 for the branch-chain characterization.
