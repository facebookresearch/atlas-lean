# E-step responsibilities of Gaussian-mixture AMICA

The posterior of the latent labels of Gaussian-mixture AMICA factors into a model responsibility and one subcomponent responsibility per source, and summing the complete-data density over the labels gives the AMICA density.

**Lemma.** Let $\Theta$ be a parameter tuple of the [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md), with label set $\mathcal{Z}$, source estimates $y^{(h)}(x) = W^{(h)}(x - c^{(h)})$ and [complete-data density](amica-complete-data-density.md) $p_\Theta(x, h, j)$, and let $x \in \mathbb{R}^d$. For each model $h$, source $i$ and subcomponent $j \in \{1, \dots, m_i\}$ put

$$
L_h(x) = \gamma_h\, \bigl|\det W^{(h)}\bigr| \prod_{i=1}^d \sum_{j'=1}^{m_i} \alpha_{hij'}\, \mathcal{N}\!\left(y^{(h)}_i(x); \mu_{hij'}, \sigma_{hij'}^2\right),
\qquad
z_{hij}(x) = \frac{\alpha_{hij}\, \mathcal{N}\!\left(y^{(h)}_i(x); \mu_{hij}, \sigma_{hij}^2\right)}{\sum_{j'=1}^{m_i} \alpha_{hij'}\, \mathcal{N}\!\left(y^{(h)}_i(x); \mu_{hij'}, \sigma_{hij'}^2\right)},
$$

$v_h(x) = L_h(x) / \sum_{h'=1}^M L_{h'}(x)$ and $u_{hij}(x) = v_h(x)\, z_{hij}(x)$. Then:

1. $p_\Theta(x, h, j) > 0$ for every label $(h, j) \in \mathcal{Z}$;
2. $\sum_{(j_1, \dots, j_d)} p_\Theta(x, h, j) = L_h(x)$ for each $h$, so the marginal $\sum_{(h, j) \in \mathcal{Z}} p_\Theta(x, h, j) = \sum_{h=1}^M L_h(x)$ equals the AMICA density $p_X(x; \Theta)$ of the model page;
3. the [posterior](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/posterior.md) of a label is $p_\Theta(h, j \mid x) = p_\Theta(x, h, j) / p_X(x; \Theta) = v_h(x) \prod_{i=1}^d z_{h i j_i}(x)$;
4. the posterior probability of the labels with model index $h$ is $v_h(x)$, and that of the labels with model index $h$ and $j_i = j$ is $u_{hij}(x)$;
5. $v_h(x) > 0$, $z_{hij}(x) > 0$ and $u_{hij}(x) > 0$, with $\sum_{h=1}^M v_h(x) = 1$, $\sum_{j=1}^{m_i} z_{hij}(x) = 1$ and $\sum_{j=1}^{m_i} u_{hij}(x) = v_h(x)$.

Computing $v_h(x_t)$ and $u_{hij}(x_t)$ at each observation $x_t$ is the E-step of the EM algorithm for this model.

## Depends on

- [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md)
- [Complete-data density of Gaussian-mixture AMICA](amica-complete-data-density.md)
- [Posterior of a latent-variable model](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/posterior.md)

## Proof depends on

- [Complete-data density of Gaussian-mixture AMICA](amica-complete-data-density.md)

## Remarks

The source's claims beyond the statement above. Palmer, Makeig, Kreutz-Delgado and Rao give the expectations of the model and subcomponent indicators as $\hat v_{ht} = L_{ht} / \sum_{h'} L_{h't}$ and $\hat z_{hijt} = Q_{hijt} / \sum_{j'} Q_{hij't}$, and write $\hat r_{hijt} = \hat v_{ht} \hat z_{hijt}$ (Section 4, Equations (15)–(17)); in the Gaussian case, with $\beta_{hij} = 1/\sigma_{hij}^2$, their $Q_{hijt}$ is $\alpha_{hij} \mathcal{N}(y^{(h)}_i(x_t); \mu_{hij}, \sigma_{hij}^2)$ and their $L_{ht}$ is $L_h(x_t)$. Their log-likelihood is $\sum_t \log \sum_h L_{ht}$ (Equation (22)). The expansion of the product of sums in item 2 and the product form in item 3 are derived here.

## Sources

- J. A. Palmer, S. Makeig, K. Kreutz-Delgado and B. D. Rao, "Newton method for the ICA mixture model", *Proceedings of the IEEE International Conference on Acoustics, Speech and Signal Processing (ICASSP)*, 2008, 1805–1808, Section 4, Equations (14)–(17) and (22), [doi:10.1109/ICASSP.2008.4517982](https://doi.org/10.1109/ICASSP.2008.4517982); authors' copy: <https://sccn.ucsd.edu/~jason/icassp08.pdf>.
