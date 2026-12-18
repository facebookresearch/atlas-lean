# Barron entropic central limit theorem

Normalized sums of i.i.d. random variables with finite variance converge to the Gaussian in relative entropy as soon as some normalized sum has finite differential entropy.

**Theorem (Barron, 1986).** Let $X_1, X_2, \ldots$ be i.i.d. real random variables with mean $0$ and variance $\sigma^2 \in (0, \infty)$, let $S_n = (X_1 + \cdots + X_n)/\sqrt{n}$, and let $\phi$ be the $\mathcal{N}(0, \sigma^2)$ density. If $S_m$ has a density with $h(S_m) > -\infty$ for some $m$, then

$$
D(S_n \,\|\, \mathcal{N}(0, \sigma^2)) = \tfrac12 \log(2\pi e \sigma^2) - h(S_n) \longrightarrow 0 \quad (n \to \infty).
$$

If $h(S_n) = -\infty$ for all $n$ (for example if $X$ is lattice), the divergence is infinite for all $n$.

## Expansion

The divergence from the Gaussian equals the entropy gap, which by de Bruijn's identity is an integral over the Ornstein–Uhlenbeck semigroup of the standardized Fisher information gap. Barron shows that this Fisher information gap converges to zero along the subsequence $S_{2^k}$ using a strict-improvement property of Fisher information under convolution, then uses monotonicity along subsequences and uniform integrability to pass to all $n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Relative entropy from the Gaussian as an entropy gap.
- De Bruijn's identity along the Ornstein–Uhlenbeck semigroup.
- Strict improvement of Fisher information under convolution of non-Gaussian laws.

## Depends on

- [Differential entropy of a real random variable](../../../Probability/high-dimensional-probability/supermodularity-of-entropy-power/entropy.md)
- [Lindeberg–Feller central limit theorem](../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Relative entropy of measures](../shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Differential entropy of a real random variable](../../../Probability/high-dimensional-probability/supermodularity-of-entropy-power/entropy.md)
- [Lindeberg–Feller central limit theorem](../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Relative entropy of measures](../shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [de Bruijn identity](de-bruijn-identity.md)
- [Stam–Blachman Fisher information inequality](stam-fisher-information-inequality.md)
- [Fisher information](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)

## Sources

- A. R. Barron, "Entropy and the central limit theorem", *The Annals of Probability* 14(1) (1986), 336–342, [doi:10.1214/aop/1176992632](https://doi.org/10.1214/aop/1176992632) (main theorem).
