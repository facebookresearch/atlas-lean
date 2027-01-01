# The EM objective of Gaussian-mixture AMICA splits into weight, demixing and component terms

**Lemma.** Let $x_1, \dots, x_N \in \mathbb{R}^d$ be data and let $\Theta$ and $\Theta'$ be parameter tuples of the [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md) with the same $d$, $M$ and $m_1, \dots, m_d$, where $\Theta'$ has entries $\gamma'_h$, $W'^{(h)}$, $c'^{(h)}$, $\alpha'_{hij}$, $\mu'_{hij}$ and $\sigma'^2_{hij}$. Let $v_{th} = v_h(x_t)$ and $u_{thij} = u_{hij}(x_t)$ be the [E-step responsibilities](amica-e-step-responsibilities.md) at $\Theta$, and put $V_h = \sum_{t=1}^N v_{th}$ and $U_{hij} = \sum_{t=1}^N u_{thij}$. Let

$$
Q(\Theta' \mid \Theta) = \sum_{t=1}^N \sum_{(h, j) \in \mathcal{Z}} p_\Theta(h, j \mid x_t) \log p_{\Theta'}(x_t, h, j)
$$

be the [EM objective](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/em-q.md) of the [complete-data density](amica-complete-data-density.md) $p_\Theta(x, h, j)$ over the finite label set $\mathcal{Z}$, where $p_\Theta(h, j \mid x)$ is the posterior. Then

$$
Q(\Theta' \mid \Theta) = A(\gamma', \alpha') + D(W', c'; \mu', \sigma'^2),
$$

where the weight term and the demixing-and-component term are

$$
A(\gamma', \alpha') = \sum_{h=1}^M V_h \log \gamma'_h + \sum_{h=1}^M \sum_{i=1}^d \sum_{j=1}^{m_i} U_{hij} \log \alpha'_{hij},
$$

$$
D(W', c'; \mu', \sigma'^2) = \sum_{h=1}^M V_h \log \bigl|\det W'^{(h)}\bigr| + \sum_{h=1}^M \sum_{i=1}^d \sum_{j=1}^{m_i} \sum_{t=1}^N u_{thij} \log \mathcal{N}\!\left(\bigl(W'^{(h)}(x_t - c'^{(h)})\bigr)_i; \mu'_{hij}, \sigma'^2_{hij}\right).
$$

The weights $V_h$, $U_{hij}$ and $u_{thij}$ depend on $\Theta$ only, so $A$ depends on $\Theta'$ only through its weights $\gamma'$, $\alpha'$, and $D$ only through its demixing matrices, offsets, means and variances.

## Depends on

- [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md)
- [Complete-data density of Gaussian-mixture AMICA](amica-complete-data-density.md)
- [E-step responsibilities of Gaussian-mixture AMICA](amica-e-step-responsibilities.md)
- [The EM objective](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/em-q.md)

## Proof depends on

- [E-step responsibilities of Gaussian-mixture AMICA](amica-e-step-responsibilities.md)

## Remarks

The source's claims beyond the statement above. Bishop writes the expected complete-data log-likelihood of a Gaussian mixture as a sum, over data points and components, of the responsibility times the log mixing weight plus the log Gaussian density (Section 9.3.1, Equations (9.36) and (9.40)). Palmer, Makeig, Kreutz-Delgado and Rao give the mixing-coefficient updates of their EM algorithm separately from the location, scale and unmixing updates (Section 4, Equations (18)–(20)). The decomposition above is derived here.

Other pages state these related results. The same splitting of the EM objective into a weights term and one term per component is proved in Lean for isotropic Gaussian mixtures ([The EM objective of an isotropic Gaussian mixture splits by component](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/mixture-models/em-q-eq-2.md)); the computation for AMICA is the same, with the posterior weights of item 4 of the E-step page.

## Sources

- C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, Section 9.3.1, pp. 442–443, Equations (9.36)–(9.40); PDF: <https://www.microsoft.com/en-us/research/wp-content/uploads/2006/01/Bishop-Pattern-Recognition-and-Machine-Learning-2006.pdf>.
- J. A. Palmer, S. Makeig, K. Kreutz-Delgado and B. D. Rao, "Newton method for the ICA mixture model", *Proceedings of the IEEE International Conference on Acoustics, Speech and Signal Processing (ICASSP)*, 2008, 1805–1808, Section 4, Equations (18)–(20), [doi:10.1109/ICASSP.2008.4517982](https://doi.org/10.1109/ICASSP.2008.4517982); authors' copy: <https://sccn.ucsd.edu/~jason/icassp08.pdf>.
