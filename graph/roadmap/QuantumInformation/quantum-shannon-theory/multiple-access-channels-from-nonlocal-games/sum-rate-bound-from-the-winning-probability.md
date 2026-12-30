# Sum-rate bound for a game channel from the uniform winning probability

When a nonlocal game cannot be won with certainty by classical strategies on uniformly random questions, the mutual information that limits the sum rate of its multiple access channel stays a fixed amount below its maximum, uniformly over product question distributions and probabilistic strategies.

Let $G=(\mathcal X_1,\mathcal X_2,\mathcal Y_1,\mathcal Y_2,W)$ be a promise-free [nonlocal game](../../quantum-foundations/two-player-nonlocal-games-classical-and-entangled-values.md) whose classical value $\omega_U(G)$ for uniformly distributed questions satisfies $\omega_U(G)<1$, let $N_G$ be its [multiple access channel](multiple-access-channel-of-a-nonlocal-game.md), and put $d=\lvert\mathcal X_1\rvert\,\lvert\mathcal X_2\rvert$; logarithms are natural throughout. For a product distribution $\pi_{X_1}\pi_{X_2}$ on $\mathcal X_1\times\mathcal X_2$ and a probabilistic strategy $p_{Y_1\mid X_1}\,p_{Y_2\mid X_2}$, let $X_i\sim\pi_{X_i}$ be the questions, $Y_i$ the answers of this strategy, and $Z$ the output of $N_G$ on the input $(X_1,Y_1;X_2,Y_2)$. Then for every $\delta$ with $0<\delta<-\log\omega_U(G)$ there is $\varepsilon>0$, depending only on $\delta$ and $\omega_U(G)$ and not on the distribution or the strategy, such that every such distribution and strategy satisfy

$$
I(X_1Y_1X_2Y_2;Z)\le\max\bigl\{(1-\varepsilon)\log d,\ \log d-\delta\bigr\},
$$

where $I$ is the [mutual information](../../../InformationTheory/entropy-and-mutual-information/mutual-information-on-finite-types-in-nats/mutual-info.md). If $\omega_U(G)>0$, one may take $\varepsilon=\varepsilon^*$, the unique solution in $(0,1-\omega_U(G))$ of

$$
\frac{\delta+h(\varepsilon^*)}{1-\varepsilon^*}=D\bigl(\varepsilon^*\,\big\|\,1-\omega_U(G)\bigr),
$$

with $h$ the [binary entropy](../../../InformationTheory/entropy-and-mutual-information/binary-entropy/entropy-of-two-complementary-probabilities.md) and $D$ the [binary relative entropy](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md).

## Depends on

- [Multiple access channel of a nonlocal game](multiple-access-channel-of-a-nonlocal-game.md)
- [Two-player nonlocal games: classical and entangled values](../../quantum-foundations/two-player-nonlocal-games-classical-and-entangled-values.md), for the classical value
- [Mutual Info](../../../InformationTheory/entropy-and-mutual-information/mutual-information-on-finite-types-in-nats/mutual-info.md), for the mutual information in nats
- [Entropy of two complementary probabilities](../../../InformationTheory/entropy-and-mutual-information/binary-entropy/entropy-of-two-complementary-probabilities.md), for the binary entropy $h$
- [Binary Relative Entropy](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md), for $D$

## Proof depends on

- [Mutual information of a game channel from the losing probability](mutual-information-from-the-losing-probability.md) (Proposition 2)
- [Data-processing inequality for the Kullback–Leibler divergence](../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md)
- [Entropy is at most the logarithm of the alphabet size](../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)
- [Entropy in nats and entropy in bits](../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md)

## Expansion

A good expansion adds pages for the bound $(\delta+h(p_L))/(1-p_L)\ge D\bigl(p_L\,\big\|\,1-\omega_U(G)\bigr)$ when $\omega_U(G)>0$, $H(Z)\ge\log d-\delta$ and $0 < p_L\le1-\omega_U(G)$, with $p_L$ the losing probability and $H(Z)$ the entropy of $Z$ (equation (32) of the source); for the facts that $x\mapsto(\delta+h(x))/(1-x)$ is continuous and increases on $(0,1)$ with limit $\delta$ at $0$ and that, when $\omega_U(G)>0$, $x\mapsto D\bigl(x\,\big\|\,1-\omega_U(G)\bigr)$ is continuous and decreases on $(0,1-\omega_U(G)]$ with limit $-\log\omega_U(G)$ at $0$; and for the bound $I(X_1Y_1X_2Y_2;Z)\le\log\bigl(\omega_U(G)\,d\bigr)$ when $p_L=0$.

## Remarks

The source's claims beyond the statement above. The best bound of this form comes from optimizing the bound over $\delta\in(0,-\log\omega_U(G))$, with $\varepsilon=\varepsilon^*$ (Remark 4).

## Sources

- F. Leditzky, M. A. Alhejji, J. Levin and G. Smith, "Playing games with multiple access channels", *Nature Communications* 11, article 1497, 2020, doi:[10.1038/s41467-020-15240-w](https://doi.org/10.1038/s41467-020-15240-w) (not read; unverified); read in arXiv:1909.02479v2, whose numbering is used here: Proposition 3 with its proof and Remark 4 (Appendix B), with the notation of Proposition 2 and the definition of $\omega_U(G)$ in Appendix A.1; the source takes logarithms to base 2, and the statement here is the same in natural logarithms.
