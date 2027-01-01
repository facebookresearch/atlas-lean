# Locally differentially private Assouad minimax lower bound

Duchi, Jordan, and Wainwright's private Assouad lemma applies to all sequentially interactive $\varepsilon$-LDP channels over a hypercube family $\{P_v\}_{v \in \{-1, +1\}^d}$, exposing an additional dimensional penalty of order $d$ in local differential privacy relative to non-private estimation.

Let $d \ge 1$, let $\mathcal{V} = \{-1, +1\}^d$, and let $\{P_v\}_{v \in \mathcal{V}} \subseteq \mathcal{P}$ be a hypercube of probability measures on $\mathcal{X}$ satisfying the $2\tau$-Hamming separation condition (Eq. 27 of Duchi, Jordan, and Wainwright 2018): there is a map $\mathsf{v} : \Theta \to \{-1, +1\}^d$ such that

$$
\Phi\bigl(\rho(\theta, \theta(P_v))\bigr) \ge 2\tau \sum_{j=1}^d \mathbf{1}\bigl\{[\mathsf{v}(\theta)]_j \ne v_j\bigr\} \qquad \text{for all } \theta \in \Theta \text{ and } v \in \mathcal{V},
$$

for some $\tau > 0$. For each coordinate $j \in \{1, \dots, d\}$, define the coordinate-averaged mixtures $P_{+j} = 2^{1-d} \sum_{v : v_j = +1} P_v$ and $P_{-j} = 2^{1-d} \sum_{v : v_j = -1} P_v$, and let $B_\infty(\mathcal{X}) = \{\gamma : \mathcal{X} \to [-1, 1] \text{ measurable}\}$.

Then for every sample size $n \ge 1$ and every privacy level $\varepsilon > 0$, the **sequentially interactive** $\varepsilon$-LDP minimax risk (infimum over all $Q \in \mathcal{Q}_\varepsilon$) satisfies

$$
\mathfrak{M}_n\bigl(\theta(\mathcal{P}), \Phi \circ \rho; \varepsilon\bigr) \ge d \tau \left(1 - \sqrt{\frac{n\, (e^{\varepsilon} - 1)^2}{2 d} \sup_{\gamma \in B_\infty(\mathcal{X})} \sum_{j=1}^d \left(\int_{\mathcal{X}} \gamma(x)\, d(P_{+j} - P_{-j})(x)\right)^2}\right)_+.
$$

## Depends on

- [Sequentially interactive locally differentially private channels](sequential-ldp-channel.md)
- [Locally private minimax risk](locally-private-minimax-risk.md)
- [Locally private mutual-information and χ² contraction for mixture families](private-chi-square-contraction-for-mixtures.md)
- [Assouad's lemma](../mul-one-sub-le-minimax.md)

## Proof depends on

- [Law of the private transcript](private-transcript-law.md)
- [Locally private mutual-information and χ² contraction for mixture families](private-chi-square-contraction-for-mixtures.md)
- [Assouad's lemma](../mul-one-sub-le-minimax.md)
- [Pinsker's inequality](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/total-variation-dist-le-sqrt-kl-div.md)

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 5.1 (Proposition 3) and Section 5.3 (Theorem 3).
