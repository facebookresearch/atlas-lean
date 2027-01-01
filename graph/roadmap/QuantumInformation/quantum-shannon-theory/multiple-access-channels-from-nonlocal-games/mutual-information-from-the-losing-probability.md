# Mutual information of a game channel from the losing probability

For the multiple access channel of a nonlocal game, the mutual information between the two senders' inputs and the output is the entropy of the output minus the losing probability times the logarithm of the number of question pairs.

Let $G=(\mathcal X_1,\mathcal X_2,\mathcal Y_1,\mathcal Y_2,W)$ be a promise-free [nonlocal game](../../quantum-foundations/two-player-nonlocal-games-classical-and-entangled-values.md), let $N_G$ be its [multiple access channel](multiple-access-channel-of-a-nonlocal-game.md), and put $d=\lvert\mathcal X_1\rvert\,\lvert\mathcal X_2\rvert$; logarithms are natural throughout. For a product distribution $\pi_{X_1}\pi_{X_2}$ on $\mathcal X_1\times\mathcal X_2$ and a probabilistic strategy $p_{Y_1\mid X_1}\,p_{Y_2\mid X_2}$, let $X_i\sim\pi_{X_i}$ be the questions, $Y_i$ the answers of this strategy, and $Z$ the output of $N_G$ on the input $(X_1,Y_1;X_2,Y_2)$, and let

$$
p_L=\sum_{(x_1,x_2,y_1,y_2)\notin W}\Pr(X_1=x_1,\,Y_1=y_1,\,X_2=x_2,\,Y_2=y_2)
$$

be the losing probability. Then

$$
I(X_1Y_1X_2Y_2;Z)=H(Z)-p_L\log d,
$$

where $I$ is the [mutual information](../../../InformationTheory/entropy-and-mutual-information/mutual-information-on-finite-types-in-nats/mutual-info.md) and $H(Z)=-\sum_z\Pr(Z=z)\log\Pr(Z=z)$ is the [entropy](../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md) of $Z$, both in nats.

## Depends on

- [Multiple access channel of a nonlocal game](multiple-access-channel-of-a-nonlocal-game.md)
- [Two-player nonlocal games: classical and entangled values](../../quantum-foundations/two-player-nonlocal-games-classical-and-entangled-values.md)
- [Mutual Info](../../../InformationTheory/entropy-and-mutual-information/mutual-information-on-finite-types-in-nats/mutual-info.md), for the mutual information in nats
- [Entropy in nats and entropy in bits](../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md), for the entropy in nats

## Proof depends on

- [Mutual information is the divergence from the product of the marginals](../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/finite-mutual-information-eq-to-real-kl.md)
- [Mutual information is entropy minus conditional entropy](../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/finite-mutual-information-eq-sub-finite.md)
- [Conditional entropy of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)
- [A point mass has zero entropy](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-pure.md)
- [Only the uniform law attains the maximal entropy](../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-eq-logb-card-iff.md)
- [Entropy in nats and entropy in bits](../../../InformationTheory/entropy-and-mutual-information/method-of-types/entropy-in-nats-and-bits.md)

## Sources

- F. Leditzky, M. A. Alhejji, J. Levin and G. Smith, "Playing games with multiple access channels", *Nature Communications* 11, article 1497, 2020, doi:[10.1038/s41467-020-15240-w](https://doi.org/10.1038/s41467-020-15240-w) (not read; unverified); read in arXiv:1909.02479v2, whose numbering is used here: Proposition 2 with its proof (Appendix B, equations (16)–(21)); the source takes logarithms to base 2, and the identity here is the same in natural logarithms.
