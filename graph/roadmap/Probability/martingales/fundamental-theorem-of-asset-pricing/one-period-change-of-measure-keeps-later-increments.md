# A one-period change of measure keeps the later martingale increments

Let $(\Omega, \mathcal F, (\mathcal F_t)_{t=0}^T, \mathbb P)$ be a filtered probability space with finite horizon $T \in \mathbb N$ and let $S = (S_t)_{t=0}^T$ be an adapted process in $\mathbb R^d$. Let $Q$ be a probability measure on $\mathcal F$ under which every $S_s$ is integrable, let $t \in \{1, \dots, T\}$, and suppose that

$$
\mathbb E_Q[S_s - S_{s-1} \mid \mathcal F_{s-1}] = 0 \qquad \text{for every } s \text{ with } t < s \le T .
$$

Let $Z > 0$ be a bounded $\mathcal F_t$-measurable random variable with $\mathbb E_Q[Z] = 1$ and $\mathbb E_Q[Z (S_t - S_{t-1}) \mid \mathcal F_{t-1}] = 0$, and let $dQ' = Z\, dQ$. Then $Q'$ is a probability measure equivalent to $Q$, every $S_s$ is $Q'$-integrable, and

$$
\mathbb E_{Q'}[S_s - S_{s-1} \mid \mathcal F_{s-1}] = 0 \qquad \text{for every } s \text{ with } t \le s \le T .
$$

## Expansion

A good expansion first compares the statement with the source cited below and completes its locator. It then separates the two uses of the [conditional Bayes formula under an absolutely continuous change of measure](../../foundations/conditional-expectation-and-conditioning/cond-exp-bayes-density.md): at the time $t$, and at the later times, where $Z$ is $\mathcal F_{s-1}$-measurable and is [taken out](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md) of the conditional expectations.

## Depends on

None.

## Proof depends on

- [Conditional Bayes formula under an absolutely continuous change of measure](../../foundations/conditional-expectation-and-conditioning/cond-exp-bayes-density.md), for $dQ' = Z\, dQ$ and the coordinates of the increments, at the time $t$ and at the later times.
- [Taking out what is known](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md), for the factor $Z$ at the later times.

## Sources

The result is derived here. The proof is in the commit message. The following reference is for the model and comparison only.

- H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, de Gruyter, Section 5.2 (not read; unverified).
