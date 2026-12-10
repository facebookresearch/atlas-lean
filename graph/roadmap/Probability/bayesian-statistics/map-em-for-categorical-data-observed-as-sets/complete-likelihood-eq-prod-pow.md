# Complete-data likelihood as a product of powers

Let $S_1, \dots, S_N$ be finite sets of
categories, $\pi$ real weights and $z_1, \dots, z_N$ latent categories with $z_i \in S_i$ for every
$i$. Then

$$\prod_{i=1}^N \mathbf 1[z_i \in S_i] \, \pi_{z_i} = \prod_j \pi_j^{n_j},
\qquad n_j = \#\{i : z_i = j\}.$$

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", display of $P(\mathbf Y, \mathbf Z \mid \pi)$ after Lemma 1.
