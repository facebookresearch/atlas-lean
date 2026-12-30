# The law of a nonnegative square-integrable variable is determined by its truncated second moments $\mathbb E\min(a^2,K^2)$

Let $K\ge0$ be a square-integrable random variable on a probability space and $\psi(a)=\mathbb E\min(a^2,K^2)$ for $a\ge0$. For every $a>0$ the right derivative of $\psi$ at $a$ exists and equals $2a\,\mathbb P(K>a)$. Consequently $\psi$ determines $\mathbb P(K>a)$ for every $a>0$, hence $\mathbb P(K=0)=1-\lim_{a\to0^+}\mathbb P(K>a)$ and the whole law of $K$, atoms included; conversely the law determines $\psi$.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the difference quotients, bounded by $2a+1$.
- [Exists Unique cdf iff](exists-unique-cdf-iff.md): a law on $\mathbb R$ is determined by its distribution function.
- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): along the increasing events $\{K>1/n\}$, whose union is $\{K>0\}$.

## Expansion

- Formalize the recovery of the law of a nonnegative variable from its truncated second moments.

## Sources

- The result is derived here.
