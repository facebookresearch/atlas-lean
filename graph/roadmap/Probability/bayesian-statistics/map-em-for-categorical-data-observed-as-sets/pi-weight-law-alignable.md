# Probability that every latent category lies in its observed set

Let $\pi$ be
nonnegative weights on a finite set of categories, let $z_1, \dots, z_N$ be independent draws from
the categorical law $\sum_j \pi_j \delta_j$, and let $S_1, \dots, S_N$ be finite sets of
categories. Then

$$\mathbb P(z_i \in S_i \text{ for every } i) = \prod_{i=1}^N \sum_{j \in S_i} \pi_j.$$

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", Eq. 1 and Lemma 1.
