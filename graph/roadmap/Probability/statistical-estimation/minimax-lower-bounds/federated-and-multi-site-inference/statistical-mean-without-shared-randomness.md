# Statistical mean estimation without shared randomness

Let $n,d,b$ be positive integers and $\varepsilon>0$. Let $\mathcal{P}_2(1)$ be the [probability distributions](../../../foundations/probability-measures/is-probability-measure.md) supported on $B_d=\{x\in\mathbb{R}^d:\|x\|_2\le1\}$, and write $\theta(P)=\mathbb{E}_P[X]$. Each of $n$ clients receives an independent observation $X_i$ with common law $P\in\mathcal{P}_2(1)$ and sends at most $b$ bits using [$\varepsilon$-local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md): $Q_i(z\mid x)\le e^\varepsilon Q_i(z\mid x')$ for all messages $z$ and $x,x'\in B_d$. The clients and server have no shared randomness.

Define $r_{\mathrm{SME}}^{\mathrm{private}}(d,n,\varepsilon,b)$ as the infimum, over these encoders and server estimators $\widehat\theta$, of $\sup_{P\in\mathcal{P}_2(1)}\mathbb{E}_P\|\widehat\theta-\theta(P)\|_2^2$, with expectation also over private protocol randomness. There is an absolute constant $C>0$ such that

$$
r_{\mathrm{SME}}^{\mathrm{private}}(d,n,\varepsilon,b)\le C\frac{d}{n\min(\varepsilon^2,\varepsilon,b,d)}.
$$

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Minimax rates for multidimensional mean estimation under local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md)

## Proof depends on

- [SQKR upper bound for empirical mean estimation](sqkr-empirical-mean-upper-bound.md)
- [Minimax rates for multidimensional mean estimation under local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md)

## Expansion

- Prove that the deterministic grouping construction applies to arbitrary positive integers $n,N,b$, including nonintegral $N/b^*$ and $nb^*/N$ and the case $b^*>N$, where $b^*=\min(\lceil\varepsilon\log_2 e\rceil,b)$ (not covered in Chen et al., 2020, Appendix D.3, deterministic grouping)
- Prove that when $N/b^*$ and $nb^*/N$ are positive integers, $N=\Theta(d)$, and independent client coefficient vectors $A_i=(A_{i1},\ldots,A_{iN})$ have a common distribution with $|A_{ij}|\le K/\sqrt d$ for an absolute constant $K$, assigning a block of $b^*$ coordinates to each group of $nb^*/N$ clients gives unbiased block-coefficient estimates after quantization and $2^{b^*}$-ary randomized response (Chen et al., 2020, Appendix D.3, Equation (12) and privatization)
- Prove that for the grouping just described, the averaged estimate of each coefficient has variance $O(1/[n\min(b^*,\varepsilon^2)])$ (Chen et al., 2020, Appendix D.3, estimation and the $\ell_2$ error)

## Remarks

The source's claims beyond the statement above. The source states that this rate is optimal whenever $\min(\varepsilon^2,\varepsilon,b)=o(d)$, protocols with shared randomness included (Chen et al., 2020, Appendix D.3, Theorem D.1); the matching lower bound is [Statistical lower bound for mean estimation under communication and privacy constraints](statistical-mean-communication-privacy-lower-bound.md).

## Sources

W.-N. Chen, P. Kairouz, and A. Özgür, *Breaking the communication-privacy-accuracy trilemma*, Advances in Neural Information Processing Systems 33 (NeurIPS), 2020, [NeurIPS](https://proceedings.neurips.cc/paper/2020/hash/222afbe0d68c61de60374b96f1d86715-Abstract.html): Appendix D.3, Theorem D.1 and Equations (11)–(12).
