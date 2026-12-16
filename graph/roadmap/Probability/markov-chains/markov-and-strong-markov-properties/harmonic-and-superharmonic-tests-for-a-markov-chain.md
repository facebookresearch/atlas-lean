# The neutral Wright–Fisher count is a martingale

Let $M\ge 1$ be an integer and let $(X_n)_{n\ge 0}$ be the neutral Wright–Fisher count chain on $\{0,1,\ldots,M\}$: a Markov chain relative to a filtration $(\mathcal F_n)_{n\ge 0}$ on a probability space whose next value, given $X_n=i$, has the law $\operatorname{Binomial}(M,i/M)$. Then the count $(X_n)_{n\ge 0}$ and the allele frequency $(X_n/M)_{n\ge 0}$ are martingales relative to $(\mathcal F_n)_{n\ge 0}$.

## Depends on

- [Markov chain with respect to a filtration](../chapman-kolmogorov-equations/is-markov-chain.md)
- [Martingales, submartingales and supermartingales](../../martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Neutral Wright–Fisher transition matrix](../../../Biology/population-genetics/wright-fisher-markov-chain/wright-fisher.md)

## Proof depends on

- [Harmonic and superharmonic tests for a Markov chain](../harmonic-and-superharmonic-tests.md)

## Proof

Let $K$ be the transition kernel and $f(i)=i$ for $0\le i\le M$, a bounded function. The mean of $\operatorname{Binomial}(M,i/M)$ is $M\cdot i/M=i$, so $Kf(i)=f(i)$ at every state, including the absorbing endpoints $0$ and $M$. The harmonic test then gives that $(f(X_n))=(X_n)$ is a martingale, and dividing by $M$ gives the statement on the frequency.

## Sources

- R. Durrett, *Probability: Theory and Examples*, fifth edition, 2019, [Example 5.1.4](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf) (the transition law) and Exercises 5.2.8 and 5.2.9 (the martingale property).
