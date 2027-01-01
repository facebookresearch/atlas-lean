# An equivalent measure with bounded density under which the prices are integrable

Let $(\Omega, \mathcal F, (\mathcal F_t)_{t=0}^T, \mathbb P)$ be a filtered probability space with finite horizon $T \in \mathbb N$ and let $S = (S_t)_{t=0}^T$ be an adapted process in $\mathbb R^d$. Write $|\cdot|$ for the Euclidean norm on $\mathbb R^d$ and put

$$
\frac{d\tilde{\mathbb P}}{d\mathbb P} = c\, \exp\Bigl(-\sum_{t=0}^T |S_t|\Bigr), \qquad c = \mathbb E\Bigl[\exp\Bigl(-\sum_{t=0}^T |S_t|\Bigr)\Bigr]^{-1} .
$$

Then $\tilde{\mathbb P}$ is a probability measure equivalent to $\mathbb P$ whose density is bounded and strictly positive, and $\mathbb E_{\tilde{\mathbb P}}[|S_t|] < \infty$ for every $t$. The measures $\mathbb P$ and $\tilde{\mathbb P}$ have the same arbitrage strategies.

## Expansion

Separate the bounds for the density and for its product with $|S_t|$ from the fact that the notion of an arbitrage depends only on the null sets of the measure.

## Depends on

- [Multi-period no arbitrage implies conditional one-period no arbitrage](no-arbitrage-implies-one-period-no-arbitrage.md) (the definition of an arbitrage strategy)

## Proof depends on

None.

## Sources

The result is derived here. The proof is in the commit message. The following reference is for the model and comparison only.

- H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, de Gruyter, Section 5.2 (not read; unverified).
