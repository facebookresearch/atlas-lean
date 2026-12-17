# Krichevsky–Trofimov binary assignment

For a binary word with symbol counts $t_0,t_1$,
its KT probability is the Bernoulli mixture with both Dirichlet parameters equal to $1/2$:
$Q(x^n)=(1/2)_{t_0}(1/2)_{t_1}/n!$, where $(a)_j$ is the rising factorial.
It equals `MathlibExt.Probability.Statistics.ktMass` at the counts of `true` and `false`
(`ktProbability_eq_ktMass`).

## Sources

- Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication version of August 16, 2024, §13.5, (13.26)–(13.27) (not read; unverified).
