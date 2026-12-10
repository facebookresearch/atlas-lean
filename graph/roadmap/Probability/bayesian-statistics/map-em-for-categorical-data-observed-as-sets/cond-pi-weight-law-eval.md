# The E-step weight is a conditional probability

Let $\pi$ be nonnegative weights on a
finite set of categories, let $z_1, \dots, z_N$ be independent draws from the categorical law
$\sum_j \pi_j \delta_j$, and let $S_1, \dots, S_N$ be finite sets of categories with
$\sum_{j \in S_i} \pi_j > 0$ for every $i$. Then for every observation $i$ and category $j$,

$$\mathbb P\bigl(z_i = j \bigm| z_{i'} \in S_{i'} \text{ for every } i'\bigr) =
\frac{\pi_j}{\sum_{j' \in S_i} \pi_{j'}} \, \mathbf 1[j \in S_i].$$

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", E-step display ($Z^{(t)}_{i,(j,k)} = E(Z_{i,(j,k)} \mid \mathbf Y_i, \pi)$).
