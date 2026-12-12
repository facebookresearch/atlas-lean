# Acceptance by the diagonal lift is a branchwise word test

Let $A$ be a simple probabilistic word automaton on a finite alphabet $\Sigma$, let $F$ be a set of its states, and let $A_1$ be its diagonal tree lift: it gives both children the same sampled successor state. For an arbitrary tree $t:\{0,1\}^*\to\Sigma$, let $t[b]$ be the infinite word of labels on successive prefixes of $b$, starting at the root. Then

$$
t\in L_{\mathrm p}(A_1,F)\quad\Longleftrightarrow\quad
\mu\{b:t[b]\in L_{\mathrm w}(A,F)\}=1.
$$

Here $\mu$ is the fair-coin measure on branches. Inside the braces, word acceptance means probability one over the word automaton’s runs; the outer measure is over the input tree’s branches.

## Depends on

- [Two probabilistic tree lifts of a simple word automaton](tree-lifts.md)
- [Almost-sure qualitative co-Büchi acceptance of a probabilistic tree automaton](probabilistic-tree-language.md)
- [Almost-sure co-Büchi acceptance of an infinite word](almost-sure-word-language.md)
- [Bernoulli product measure on configuration space](../../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)

## Proof depends on

- [Run measures and branch measures for tree acceptance](run-and-branch-measures.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre, “Alternating Tree Automata with Qualitative Semantics”, [*ACM Transactions on Computational Logic* 22(1), 1–24 (2020)](https://doi.org/10.1145/3431860), [arXiv:2002.03664v2](https://arxiv.org/abs/2002.03664v2), Lemma 4.3 (credited there to Carayol, Haddad and Serre, Proposition 43).
- A. Carayol, A. Haddad and O. Serre, “Randomization in Automata on Infinite Trees”, [*ACM Transactions on Computational Logic* 15(3), Article 24 (2014)](https://doi.org/10.1145/2629336), [author version](https://inria.hal.science/hal-01260669v1/file/CHS13_ACM_ToCL.pdf), Proposition 43, its Claim 44, and the uses of Proposition 42, Tonelli's theorem and Lemma 40 at the end of its proof.
