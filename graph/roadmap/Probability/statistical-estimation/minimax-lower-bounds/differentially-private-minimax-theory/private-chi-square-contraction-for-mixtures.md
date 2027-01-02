# Locally private mutual-information contraction for mixture families

Passing a mixture of distributions $\{P_v\}_{v \in \mathcal{V}}$ through an $\varepsilon$-locally differentially private channel contracts the mutual information $I(V; Z_{1:n})$: non-interactive channels obey the variational $B_\infty$ bound, while sequentially interactive channels obey the pairwise total-variation tensorization bound.

Let $\mathcal{V}$ be a finite index set with $|\mathcal{V}| \ge 2$, let $\{P_v\}_{v \in \mathcal{V}}$ be probability measures on $\mathcal{X}$ with uniform mixture $\bar{P} = \frac{1}{|\mathcal{V}|} \sum_{v \in \mathcal{V}} P_v$, and let $V$ be drawn uniformly from $\mathcal{V}$. Conditioned on $V = v$, let $X_1, \dots, X_n$ be i.i.d. draws from $P_v$ processed by an $\varepsilon$-LDP channel $Q = (Q_1, \dots, Q_n)$ ($\varepsilon > 0$) to produce transcript $Z_{1:n} = (Z_1, \dots, Z_n)$.

1. **Non-interactive variational mutual-information contraction (Section 4.1, Eq. 22 and Theorem 2).** When $Q \in \mathcal{Q}_{\varepsilon, \mathrm{ni}}$ is **non-interactive**, the output marginals $M_v^n = \bigotimes_{i=1}^n (Q_i \circ P_v)$ factorize, and letting $B_\infty(\mathcal{X}) = \{\gamma : \mathcal{X} \to [-1, 1] \text{ measurable}\}$,

$$
I(V; Z_{1:n}) \le n\, (e^{\varepsilon} - 1)^2 \sup_{\gamma \in B_\infty(\mathcal{X})} \frac{1}{|\mathcal{V}|} \sum_{v \in \mathcal{V}} \left(\int_{\mathcal{X}} \gamma(x)\, d(P_v - \bar{P})(x)\right)^2.
$$

2. **Sequentially interactive pairwise-TV mutual-information bound (Section 3.3, Corollary 3, Eq. 15).** For **any** sequentially interactive channel $Q \in \mathcal{Q}_\varepsilon$, convexity of KL divergence combined with interactive KL tensorization gives

$$
I(V; Z_{1:n}) \le \frac{1}{|\mathcal{V}|^2} \sum_{v, v' \in \mathcal{V}} D_{\mathrm{KL}}(M_v^n \| M_{v'}^n) \le \frac{4 n\, (e^{\varepsilon} - 1)^2}{|\mathcal{V}|^2} \sum_{v, v' \in \mathcal{V}} \|P_v - P_{v'}\|_{\mathrm{TV}}^2.
$$

Duchi, Jordan, and Wainwright (2018, Section 4.1) explicitly restrict the sharper variational $B_\infty$ mutual-information bound (1) to non-interactive channels, while proving an interactive variational paired-divergence counterpart in Section 5.3 for Assouad's method.

## Depends on

- [Sequentially interactive locally differentially private channels](sequential-ldp-channel.md)
- [Non-interactive channels](non-interactive-channel.md)
- [Law of the private transcript](private-transcript-law.md)
- [Duchi–Jordan–Wainwright KL contraction bound under local differential privacy](private-kl-contraction-bound.md)
- [Chi-square divergence](../../../../InformationTheory/information-inequalities/renyi-chi-square-and-hockey-stick-divergences/chi-square-divergence.md)
- [Tensorization of KL divergence and product Pinsker bounds](../../../../InformationTheory/information-inequalities/kl-tensorization-and-product-conditioning/kl-tensorization-for-products.md)

## Proof depends on

- [Duchi–Jordan–Wainwright KL contraction bound under local differential privacy](private-kl-contraction-bound.md)
- [Chi-square divergence](../../../../InformationTheory/information-inequalities/renyi-chi-square-and-hockey-stick-divergences/chi-square-divergence.md)
- [Tensorization of KL divergence and product Pinsker bounds](../../../../InformationTheory/information-inequalities/kl-tensorization-and-product-conditioning/kl-tensorization-for-products.md)

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 3.3 (Corollary 3, Eq. 15), Section 4.1 (Eq. 22), and Section 4.3 (Theorem 2).
