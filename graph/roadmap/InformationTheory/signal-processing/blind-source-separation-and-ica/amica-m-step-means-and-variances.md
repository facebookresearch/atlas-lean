# M-step of Gaussian-mixture AMICA for the subcomponent means and variances

**Lemma.** Let $N \ge 1$, let $x_1, \dots, x_N \in \mathbb{R}^d$ and let $\Theta$ be a parameter tuple of the [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md), with source estimates $y^{(h)}(x) = W^{(h)}(x - c^{(h)})$ and [E-step responsibilities](amica-e-step-responsibilities.md) $u_{thij} = u_{hij}(x_t)$ at $\Theta$. Fix a model $h$, a source $i$ and a subcomponent $j \in \{1, \dots, m_i\}$, write $s_t = y^{(h)}_i(x_t)$ for the current residuals, and suppose that $s_1, \dots, s_N$ are not all equal. Put $U = \sum_{t=1}^N u_{thij}$,

$$
\mu^+ = \frac{1}{U} \sum_{t=1}^N u_{thij}\, s_t, \qquad \sigma^{2,+} = \frac{1}{U} \sum_{t=1}^N u_{thij}\, (s_t - \mu^+)^2,
$$

and, for $\mu \in \mathbb{R}$ and $\sigma^2 > 0$, $C(\mu, \sigma^2) = \sum_{t=1}^N u_{thij} \log \mathcal{N}(s_t; \mu, \sigma^2)$. Then $U > 0$, $\sigma^{2,+} > 0$, and

$$
C(\mu, \sigma^2) \le C(\mu^+, \sigma^{2,+}) \quad \text{for all } \mu \in \mathbb{R} \text{ and } \sigma^2 > 0.
$$

$C(\mu, \sigma^2)$ is the summand of index $(h, i, j)$ in the component part of the [EM objective](amica-em-objective-decomposition.md) $Q(\cdot \mid \Theta)$ when the demixing matrices and offsets are held at those of $\Theta$. If $s_1 = \dots = s_N$ (for instance if $N = 1$), then $\sigma^{2,+} = 0$ is not an admissible variance, and the lemma does not apply.

## Depends on

- [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md)
- [E-step responsibilities of Gaussian-mixture AMICA](amica-e-step-responsibilities.md)
- [The EM objective of Gaussian-mixture AMICA splits into weight, demixing and component terms](amica-em-objective-decomposition.md)

## Proof depends on

- [E-step responsibilities of Gaussian-mixture AMICA](amica-e-step-responsibilities.md)
- [With positive total weight, the weighted mean minimizes the weighted sum of squared distances](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/mixture-models/sum-mul-norm-sub-sq-mean-le.md), for the mean
- [Linear lower bound for the exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md), for the variance: at $x = \log \tau$ it gives $\log \tau \le \tau - 1$ for every $\tau > 0$

## Remarks

The source's claims beyond the statement above. Bishop states that, with the posterior weights held fixed, maximizing the expected complete-data log-likelihood of a Gaussian mixture over the means and covariances gives the posterior-weighted mean and the posterior-weighted covariance about that new mean (Section 9.3.1, p. 443, with Equations (9.17) and (9.19) of Section 9.2.2, pp. 435–436). That statement is about the responsibilities of a Gaussian mixture; the lemma above, with the AMICA weights $u_{thij}$ in one dimension, is not a special case of it and is derived here. Palmer, Makeig, Kreutz-Delgado and Rao update the location and scale of each subcomponent by their Equations (19) and (20) (Section 4); for a Gaussian subcomponent with precision $\beta_{hij} = 1/\sigma_{hij}^2$, Equation (19) gives $\mu^+$, while Equation (20) gives the inverse of the weighted mean square of $s_t - \mu_{hij}$ about the previous mean $\mu_{hij}$, not about $\mu^+$.

## Sources

- C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, Section 9.2.2, pp. 435–436, Equations (9.17)–(9.19), and Section 9.3.1, p. 443; PDF: <https://www.microsoft.com/en-us/research/wp-content/uploads/2006/01/Bishop-Pattern-Recognition-and-Machine-Learning-2006.pdf>.
- J. A. Palmer, S. Makeig, K. Kreutz-Delgado and B. D. Rao, "Newton method for the ICA mixture model", *Proceedings of the IEEE International Conference on Acoustics, Speech and Signal Processing (ICASSP)*, 2008, 1805–1808, Section 4, Equations (19) and (20), [doi:10.1109/ICASSP.2008.4517982](https://doi.org/10.1109/ICASSP.2008.4517982); authors' copy: <https://sccn.ucsd.edu/~jason/icassp08.pdf>.
