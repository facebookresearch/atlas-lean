# M-step of Gaussian-mixture AMICA for the mixing weights

**Lemma.** Let $N \ge 1$, let $x_1, \dots, x_N \in \mathbb{R}^d$ and let $\Theta$ be a parameter tuple of the [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md). With the [E-step responsibilities](amica-e-step-responsibilities.md) $v_{th} = v_h(x_t)$ and $u_{thij} = u_{hij}(x_t)$ at $\Theta$, put $V_h = \sum_{t=1}^N v_{th}$, $U_{hij} = \sum_{t=1}^N u_{thij}$ and

$$
\gamma^+_h = \frac{V_h}{N}, \qquad \alpha^+_{hij} = \frac{U_{hij}}{V_h}.
$$

Then every $\gamma^+_h$ and $\alpha^+_{hij}$ is positive, $\sum_{h=1}^M \gamma^+_h = 1$ and $\sum_{j=1}^{m_i} \alpha^+_{hij} = 1$ for each $h$ and $i$. Moreover, for all positive $\gamma'_1, \dots, \gamma'_M$ with $\sum_h \gamma'_h = 1$ and all positive $\alpha'_{hij}$ with $\sum_{j=1}^{m_i} \alpha'_{hij} = 1$ for each $h$ and $i$, the weight term of the [EM objective](amica-em-objective-decomposition.md) satisfies

$$
A(\gamma', \alpha') \le A(\gamma^+, \alpha^+), \qquad A(\gamma', \alpha') = \sum_{h=1}^M V_h \log \gamma'_h + \sum_{h=1}^M \sum_{i=1}^d \sum_{j=1}^{m_i} U_{hij} \log \alpha'_{hij}.
$$

So $\gamma^+$ and $\alpha^+$ maximize the EM objective $Q(\cdot \mid \Theta)$ over the mixing weights when the demixing matrices, offsets, means and variances are held fixed.

## Depends on

- [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md)
- [E-step responsibilities of Gaussian-mixture AMICA](amica-e-step-responsibilities.md)
- [The EM objective of Gaussian-mixture AMICA splits into weight, demixing and component terms](amica-em-objective-decomposition.md)

## Proof depends on

- [E-step responsibilities of Gaussian-mixture AMICA](amica-e-step-responsibilities.md)
- [The EM objective of Gaussian-mixture AMICA splits into weight, demixing and component terms](amica-em-objective-decomposition.md)
- [The weighted log-likelihood is bounded by its value at the normalized counts](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/mixture-models/sum-mul-log-le-sum-mul-log-div.md)

## Remarks

The source's claims beyond the statement above. Palmer, Makeig, Kreutz-Delgado and Rao state that optimizing the mixing coefficients in their EM algorithm gives $\gamma_h^{l+1} = \frac{1}{N} \sum_t \hat v_{ht}$ and $\alpha_{hij}^{l+1} = \frac{1}{N \gamma_h^{l+1}} \sum_t \hat r_{hijt}$ (Section 4, Equation (18)); since $N \gamma^{l+1}_h = V_h$ and $\hat r_{hijt} = u_{thij}$, these are $\gamma^+_h$ and $\alpha^+_{hij}$. The source gives no proof that these weights maximize; the inequality is derived here.

## Sources

- J. A. Palmer, S. Makeig, K. Kreutz-Delgado and B. D. Rao, "Newton method for the ICA mixture model", *Proceedings of the IEEE International Conference on Acoustics, Speech and Signal Processing (ICASSP)*, 2008, 1805–1808, Section 4, Equation (18), [doi:10.1109/ICASSP.2008.4517982](https://doi.org/10.1109/ICASSP.2008.4517982); authors' copy: <https://sccn.ucsd.edu/~jason/icassp08.pdf>.
