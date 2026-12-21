# Poisson random measure with σ-finite intensity

Let $(E, \mathcal{E}, \mu)$ be a $\sigma$-finite measure space. On a probability space with law $P$, a **Poisson random measure** on $E$ with intensity $\mu$ is a random measure $N$ on $(E, \mathcal{E})$, whose measure at every outcome is a countable sum of finite measures that take nonnegative integer values on every measurable set, such that each evaluation $N(A)$ is measurable for $A\in\mathcal E$ and:

1. for every $A \in \mathcal{E}$, $N(A)$ is Poisson distributed with mean $\mu(A)$ when $\mu(A) < \infty$, and $N(A) = \infty$ almost surely when $\mu(A) = \infty$;
2. for pairwise disjoint $A_1, \dots, A_k \in \mathcal{E}$, the random variables $N(A_1), \dots, N(A_k)$ are jointly independent.

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017), Definition 3.1 and (1.4).
- P. Sousi, *Advanced Probability* (2011), [§7.1, definition before Theorem 7.3 and its existence proof, (7.1)](http://www.statslab.cam.ac.uk/~ps422/lectures.pdf#page=71), defines the counts for σ-finite intensity by their Poisson laws and independence on disjoint sets, with the infinite-parameter convention given before Proposition 7.1. The construction sums finite counting measures; requiring such a decomposition for every sample is explicit here, not a separate clause of Sousi's definition.
