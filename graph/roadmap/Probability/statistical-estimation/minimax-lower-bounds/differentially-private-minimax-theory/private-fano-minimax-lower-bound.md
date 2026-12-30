# Locally differentially private Fano minimax lower bound

Combining Fano's multiple-hypothesis testing lower bound with the non-interactive variational mutual-information contraction bound yields Duchi, Jordan, and Wainwright's private Fano method over $2\delta$-separated packings for non-interactive $\varepsilon$-LDP channels.

Let $\mathcal{V}$ be a finite packing index set with $|\mathcal{V}| \ge 2$, and let $\{P_v\}_{v \in \mathcal{V}} \subseteq \mathcal{P}$ be probability distributions on $\mathcal{X}$ whose parameters satisfy the separation condition $\rho(\theta(P_v), \theta(P_w)) \ge 2\delta$ for all distinct $v, w \in \mathcal{V}$ ($\delta > 0$). Let $\bar{P} = |\mathcal{V}|^{-1} \sum_{v \in \mathcal{V}} P_v$ be the uniform mixture, and define the bounded-test-function variance

$$
\sigma^2(\mathcal{V}) = \sup_{\gamma : \mathcal{X} \to [-1, 1]} \frac{1}{|\mathcal{V}|} \sum_{v \in \mathcal{V}} \left(\int_{\mathcal{X}} \gamma(x)\, d(P_v - \bar{P})(x)\right)^2.
$$

For every sample size $n \ge 1$ and every privacy budget $\varepsilon > 0$, the **non-interactive** $\varepsilon$-LDP minimax risk (infimum over $Q \in \mathcal{Q}_{\varepsilon, \mathrm{ni}}$, Proposition 2 at $t = 0$) satisfies

$$
\mathfrak{M}_n^{\mathrm{ni}}\bigl(\theta(\mathcal{P}), \Phi \circ \rho; \varepsilon\bigr) \ge \frac{\Phi(\delta)}{2}\left(1 - \frac{n\, (e^{\varepsilon} - 1)^2\, \sigma^2(\mathcal{V}) + \log 2}{\log |\mathcal{V}|}\right)_+,
$$

with all logarithms in nats and $\log |\mathcal{V}| \ge \log 2 > 0$.

## Depends on

- [Sequentially interactive locally differentially private channels](sequential-ldp-channel.md)
- [Non-interactive channels](non-interactive-channel.md)
- [Non-interactive locally private minimax risk](non-interactive-locally-private-minimax-risk.md)
- [Locally private mutual-information and χ² contraction for mixture families](private-chi-square-contraction-for-mixtures.md)
- [Fano minimax lower bound for estimation over a separated packing](../fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)

## Proof depends on

- [Law of the private transcript](private-transcript-law.md)
- [Locally private mutual-information and χ² contraction for mixture families](private-chi-square-contraction-for-mixtures.md)
- [Fano minimax lower bound for estimation over a separated packing](../fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 3.3 (Corollary 3, Eq. 15) and Section 4.1 (Proposition 2, Eq. 22).
