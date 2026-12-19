# Statistical lower bound for mean estimation under communication and privacy constraints

Let $n,d,b$ be positive integers and $\varepsilon>0$, and put $m=\min(\varepsilon^2,\varepsilon,b)$. Let $\mathcal{P}_2(1)$ be the [probability distributions](../../../foundations/probability-measures/is-probability-measure.md) supported on $B_d=\{x\in\mathbb{R}^d:\|x\|_2\le1\}$, and write $\theta(P)=\mathbb{E}_P[X]$. Each of $n$ clients receives an independent observation $X_i$ with common law $P\in\mathcal{P}_2(1)$ and sends at most $b$ bits through a channel that, conditional on any shared randomness, obeys [$\varepsilon$-local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md). Define

$$
r_{\mathrm{SME}}(d,n,\varepsilon,b)=\inf_{Q,\widehat\theta}\sup_{P\in\mathcal{P}_2(1)}\mathbb{E}_P\|\widehat\theta-\theta(P)\|_2^2,
$$

where the infimum runs over such encoders, with shared randomness allowed, and over server estimators $\widehat\theta$, and the expectation is also over the protocol's randomness. There is an absolute constant $c>0$ such that, along any sequence of these parameters with $m/d\to0$ and $nm>d$, for all sufficiently large indices,

$$
r_{\mathrm{SME}}(d,n,\varepsilon,b)\ge c\frac{d}{nm}.
$$

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Minimax rates for multidimensional mean estimation under local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md)

## Proof depends on

- [Minimax rates for multidimensional mean estimation under local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md)
- [Information-theoretic minimax lower bounds for communication-constrained distributed estimation](communication-constrained-distributed-minimax-lower-bound.md)

## Expansion

- Prove that for the product Bernoulli model $Y\sim\prod_{j=1}^d\mathrm{Ber}(\theta_j)$ with $\theta\in[1/2-\delta,1/2+\delta]^d$ and fixed $0<\delta<1/2$, the score function has variance of order $1$ (used without proof in Chen et al., 2020, Appendix D.2, citing Barnes, Han and Özgür, 2019, Corollary 4).
- Prove that for the product Bernoulli model $Y\sim\prod_{j=1}^d\mathrm{Ber}(\theta_j)$ with $\theta\in[1/2-\delta,1/2+\delta]^d$ and fixed $0<\delta<1/2$, the score function has sub-Gaussian norm of order $1$ (used without proof in Chen et al., 2020, Appendix D.2, citing Barnes, Han and Özgür, 2019, Corollary 4).
- Prove that the worst-case squared Euclidean error for estimating the parameter of this product Bernoulli model from $n$ samples under the communication and privacy constraints is bounded below by a constant times $d^2/(nm)$ in the regime $m/d\to0$ and $nm>d$ (used without proof in Chen et al., 2020, Appendix D.2, citing Barnes, Han and Özgür, 2019, Corollary 8, and Barnes, Chen and Özgür, 2020, Propositions 2 and 4)
- Prove that $X_i=Y_i/\sqrt d$ maps this Bernoulli model into $B_d$ with mean $\theta/\sqrt d$, scaling its parameter-estimation lower bound to a constant times $d/(nm)$ (Chen et al., 2020, Appendix D.2, normalization of the Bernoulli model)

## Remarks

The source's claims beyond the statement above. The source states that the rate $d/(n\min(\varepsilon^2,\varepsilon,b))$ is attained, so that the bound is optimal whenever $\min(\varepsilon^2,\varepsilon,b)=o(d)$ (Chen et al., 2020, Appendix D.3, Theorem D.1); the matching upper bound without shared randomness is [Statistical mean estimation without shared randomness](statistical-mean-without-shared-randomness.md).

## Sources

W.-N. Chen, P. Kairouz, and A. Özgür, *Breaking the communication-privacy-accuracy trilemma*, Advances in Neural Information Processing Systems 33 (NeurIPS), 2020, [NeurIPS](https://proceedings.neurips.cc/paper/2020/hash/222afbe0d68c61de60374b96f1d86715-Abstract.html): Appendix D.2, the product Bernoulli construction and its normalization; Appendix D.3, Theorem D.1, optimality clause.
