# Duchi–Jordan–Wainwright KL contraction bound under local differential privacy

For any $\varepsilon$-locally differentially private channel $Q$, the symmetrized Kullback–Leibler divergence between two marginal output distributions $M_1 = Q \circ P_1$ and $M_2 = Q \circ P_2$ is bounded above by $\min\{4, e^{2\varepsilon}\}(e^\varepsilon - 1)^2$ times the squared total variation distance $\|P_1 - P_2\|_{\mathrm{TV}}^2$ between the input distributions.

Let $\varepsilon \ge 0$ and let $Q$ be a single-observation Markov kernel from $\mathcal{X}$ to $\mathcal{Z}$ satisfying $\varepsilon$-local differential privacy: $Q(S \mid x) \le e^{\varepsilon} Q(S \mid x')$ for all $x, x' \in \mathcal{X}$ and measurable $S \subseteq \mathcal{Z}$. For any two probability measures $P_1, P_2$ on $\mathcal{X}$, let $M_j(S) = \int_{\mathcal{X}} Q(S \mid x)\, dP_j(x)$ ($j = 1, 2$) denote the induced marginal laws on $\mathcal{Z}$.

Then their symmetrized Kullback–Leibler divergence satisfies

$$
D_{\mathrm{KL}}(M_1 \| M_2) + D_{\mathrm{KL}}(M_2 \| M_1) \le \min\{4, e^{2\varepsilon}\}\, (e^{\varepsilon} - 1)^2\, \|P_1 - P_2\|_{\mathrm{TV}}^2,
$$

where $\|P_1 - P_2\|_{\mathrm{TV}} = \sup_{A} |P_1(A) - P_2(A)|$. Moreover, for any sequentially interactive $\varepsilon$-LDP channel $Q \in \mathcal{Q}_\varepsilon$ acting on product distributions $\bigotimes_{i=1}^n P_{1, i}$ and $\bigotimes_{i=1}^n P_{2, i}$, Corollary 3 of Duchi, Jordan, and Wainwright (2018) yields the tensorization inequality

$$
D_{\mathrm{KL}}(M_1^n \| M_2^n) \le 4 (e^{\varepsilon} - 1)^2 \sum_{i=1}^n \|P_{1, i} - P_{2, i}\|_{\mathrm{TV}}^2,
$$

where $M_j^n$ is the law of the private transcript $Z_{1:n}$ when $X_{1:n} \sim \bigotimes_{i=1}^n P_{j, i}$.

## Depends on

- [Sequentially interactive locally differentially private channels](sequential-ldp-channel.md)
- [Law of the private transcript](private-transcript-law.md)
- [Strong data-processing inequality for KL divergence](../../../../InformationTheory/information-inequalities/strong-data-processing-and-dobrushin-s-coefficie/kl-div-comp-le-dobrushin-coeff-mul.md)
- [Pinsker's inequality](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/total-variation-dist-le-sqrt-kl-div.md)

## Proof depends on

- [Sequentially interactive locally differentially private channels](sequential-ldp-channel.md)
- [Law of the private transcript](private-transcript-law.md)
- [Strong data-processing inequality for KL divergence](../../../../InformationTheory/information-inequalities/strong-data-processing-and-dobrushin-s-coefficie/kl-div-comp-le-dobrushin-coeff-mul.md)

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 3.3, Theorem 1 (Eq. 12) and Corollary 3 (Eq. 14).
