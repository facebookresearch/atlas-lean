# A sentence is inseparable from a stronger one exactly when it Σ-entails it

Let $F$ be a fragment of first-order logic, $\varphi_1$ and $\varphi_2$ two $F$-sentences with $\varphi_2 \models \varphi_1$, and $\Sigma$ a signature. The [notions](conservative-extensions-and-sigma-entailment.md) below are taken for $F$.

1. $\varphi_2$ $\Sigma$-entails $\varphi_1$.
2. $\varphi_1$ and $\varphi_2$ are $\Sigma$-inseparable if and only if $\varphi_1$ $\Sigma$-entails $\varphi_2$.

In particular, let $\chi$ be an $F$-sentence such that $\varphi_1 \wedge \chi$ is an $F$-sentence too. Then the following are equivalent: $\varphi_1 \wedge \chi$ is a conservative extension of $\varphi_1$; $\varphi_1$ and $\varphi_1 \wedge \chi$ are $\mathrm{sig}(\varphi_1)$-inseparable; $\varphi_1$ $\mathrm{sig}(\varphi_1)$-entails $\varphi_1 \wedge \chi$.

## Depends on

- [Conservative extensions and Σ-entailment in fragments of first-order logic](conservative-extensions-and-sigma-entailment.md)

## Proof depends on

None. Entailment between sentences is transitive, and the rest is unfolding the definitions.

## Expansion

Compare the statement with the reductions between the four decision problems in the paper cited below.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). In the numbering of the long version arXiv:1705.10115v1: Definition 1 and the reductions between the four problems, Section 2, p. 4, for the notions and for passing between the problems.
- The statement in this form, for a stronger sentence in place of a conjunction, is derived here.
