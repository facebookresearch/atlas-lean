# Communication and privacy lower bound for empirical mean estimation

Let $n,d,b$ be positive integers and $\varepsilon>0$, and put $m=\min(\varepsilon^2,\varepsilon,b)$. Let $B_d=\{x\in\mathbb{R}^d:\|x\|_2\le1\}$. Define

$$
r_{\mathrm{ME}}(d,n,\varepsilon,b)=\inf_{Q,\widehat x}\sup_{x_1,\ldots,x_n\in B_d}\mathbb{E}\left\|\widehat x-\frac1n\sum_{i=1}^n x_i\right\|_2^2,
$$

where $Q=(Q_1,\ldots,Q_n)$ ranges over client encoders, each client encodes only its own vector into at most $b$ bits, shared randomness is allowed, and, conditional on any shared randomness, each channel obeys [$\varepsilon$-local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md), namely $Q_i(z\mid x)\le e^\varepsilon Q_i(z\mid x')$ for all output messages $z$ and $x,x'\in B_d$. The expectation is over the protocol's randomness, and the infimum includes the server's estimator.

There is an absolute constant $c>0$ such that, along any sequence of these parameters with $m/d\to0$ and $nm>d$, for all sufficiently large indices,

$$
r_{\mathrm{ME}}(d,n,\varepsilon,b)\ge c\frac{d}{nm}.
$$

## Depends on

- [Minimax rates for multidimensional mean estimation under local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md)

## Proof depends on

- [Statistical lower bound for mean estimation under communication and privacy constraints](statistical-mean-communication-privacy-lower-bound.md)
- [Minimax rates for multidimensional mean estimation under local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md)
- [Information-theoretic minimax lower bounds for communication-constrained distributed estimation](communication-constrained-distributed-minimax-lower-bound.md)

## Expansion

- Prove that for independent $X_i$ with common law $P$ on $B_d$, mean $\theta(P)=\mathbb{E}_P[X_i]$, empirical mean $\bar X=n^{-1}\sum_iX_i$, and any estimator $\widehat x$, $\mathbb{E}\|\widehat x-\bar X\|_2^2\ge\mathbb{E}\|\widehat x-\theta(P)\|_2^2-2\sqrt{\mathbb{E}\|\widehat x-\theta(P)\|_2^2\,\mathbb{E}\|\bar X-\theta(P)\|_2^2}$ (Chen et al., 2020, Appendix D.2, Equation (10))
- Prove that independent $X_i$ with common law supported on $B_d$ satisfy $\mathbb{E}\|\bar X-\theta(P)\|_2^2\le C/n$ for an absolute constant $C$ (stated without proof in Chen et al., 2020, Appendix D.2, after Equation (10))

## Sources

W.-N. Chen, P. Kairouz, and A. Özgür, *Breaking the communication-privacy-accuracy trilemma*, Advances in Neural Information Processing Systems 33 (NeurIPS), 2020, [NeurIPS](https://proceedings.neurips.cc/paper/2020/hash/222afbe0d68c61de60374b96f1d86715-Abstract.html): Section 2, Theorem 2.1; Appendix D.2, Equation (10).
