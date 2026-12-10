# The observed-data likelihood is the marginal of the complete-data likelihood

Let
$S_1, \dots, S_N$ be finite sets of categories and $\pi$ real weights. Then

$$\sum_{z} \prod_{i=1}^N \mathbf 1[z_i \in S_i] \, \pi_{z_i} =
\prod_{i=1}^N \sum_{j \in S_i} \pi_j,$$

the sum running over all assignments $z$ of a category to each observation.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", Lemma 1 and the display of $P(\mathbf Y, \mathbf Z \mid \pi)$.
