# One blockwise generalized EM step of Gaussian-mixture AMICA does not decrease the log-likelihood

**Theorem.** Let $N \ge 1$, let $x_1, \dots, x_N \in \mathbb{R}^d$ and let $\Theta$ be a parameter tuple of the [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md), with AMICA density $p_X(x; \Theta)$ and log-likelihood $\ell(\Theta) = \sum_{t=1}^N \log p_X(x_t; \Theta)$. Suppose that for every model $h$ and source $i$ the residuals $y^{(h)}_i(x_1), \dots, y^{(h)}_i(x_N)$, where $y^{(h)}(x) = W^{(h)}(x - c^{(h)})$, are not all equal. Let $\Theta^+$ be obtained from $\Theta$ as follows:

1. compute the [E-step responsibilities](amica-e-step-responsibilities.md) $v_{th} = v_h(x_t)$ and $u_{thij} = u_{hij}(x_t)$ at $\Theta$;
2. take the mixing weights $\gamma^+_h$ and $\alpha^+_{hij}$ of the [M-step for the mixing weights](amica-m-step-mixing-weights.md);
3. take the means $\mu^+_{hij}$ and variances $\sigma^{2,+}_{hij}$ of the [M-step for the subcomponent means and variances](amica-m-step-means-and-variances.md), computed from the residuals $y^{(h)}_i(x_t)$ at $\Theta$;
4. take any matrices $W^{+(h)} \in \mathrm{GL}(d, \mathbb{R})$ and offsets $c^{+(h)} \in \mathbb{R}^d$ such that $D(W^+, c^+; \mu^+, \sigma^{2,+}) \ge D(W, c; \mu^+, \sigma^{2,+})$, where $D$ is the demixing-and-component term of the [EM objective](amica-em-objective-decomposition.md), with the weights $v_{th}$ and $u_{thij}$ of step 1; for instance $W^{+(h)} = W^{(h)}$ and $c^{+(h)} = c^{(h)}$.

Then $\Theta^+$ is a parameter tuple of the model and $\ell(\Theta^+) \ge \ell(\Theta)$. This is a blockwise generalized EM step: steps 2 and 3 maximize $Q(\cdot \mid \Theta)$ over their own blocks of parameters with the other parameters held fixed, and step 4 only does not decrease it, with equality allowed. So the guarantee is that the log-likelihood does not decrease; the theorem claims neither a strict increase nor that $\Theta^+$ maximizes $Q(\cdot \mid \Theta)$ over all parameters jointly. Consequently, along a sequence $\Theta^{(0)}, \Theta^{(1)}, \dots$ in which each $\Theta^{(k+1)}$ is obtained from $\Theta^{(k)}$ in this way, under the residual hypothesis at every $\Theta^{(k)}$, the log-likelihood $\ell(\Theta^{(k)})$ is nondecreasing in $k$.

## Depends on

- [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md)
- [E-step responsibilities of Gaussian-mixture AMICA](amica-e-step-responsibilities.md)
- [The EM objective of Gaussian-mixture AMICA splits into weight, demixing and component terms](amica-em-objective-decomposition.md)
- [M-step of Gaussian-mixture AMICA for the mixing weights](amica-m-step-mixing-weights.md)
- [M-step of Gaussian-mixture AMICA for the subcomponent means and variances](amica-m-step-means-and-variances.md)

## Proof depends on

- [Complete-data density of Gaussian-mixture AMICA](amica-complete-data-density.md)
- [E-step responsibilities of Gaussian-mixture AMICA](amica-e-step-responsibilities.md)
- [The EM objective of Gaussian-mixture AMICA splits into weight, demixing and component terms](amica-em-objective-decomposition.md)
- [M-step of Gaussian-mixture AMICA for the mixing weights](amica-m-step-mixing-weights.md)
- [M-step of Gaussian-mixture AMICA for the subcomponent means and variances](amica-m-step-means-and-variances.md)
- [The EM theorem](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/log-lik-le-of-em-q-le.md)

## Remarks

The source's claims beyond the statement above. Palmer, Makeig, Kreutz-Delgado and Rao compute the responsibilities by their Equation (17), the mixing weights by Equation (18) and the location and scale parameters by Equations (19) and (20), and update the unmixing matrices by the Newton method of their Section 3.3 with conditional time averages in place of expectations; the model centres change only through a reparameterization that leaves the density unchanged (Section 2.1). They compute the log-likelihood by Equation (22) and state no monotonicity result, and their Newton step is not shown to increase the objective, which is why step 4 above asks only that the demixing update not decrease $D$. Bishop explains that each cycle of the EM algorithm, and of the generalized EM algorithm, whose M-step only increases the expected complete-data log-likelihood, increases the log-likelihood unless it is already at a maximum, and describes the variant that maximizes over groups of parameters in turn with the others held fixed (Section 9.4, pp. 450–454); that strict-increase wording is stronger than the nondecrease stated above, which allows equality. The Hessian result of Palmer, Makeig, Kreutz-Delgado and Rao (Section 3.2, Theorem 1) concerns the asymptotic stability of their Newton iteration at the optimum and gives no guarantee for a single step. Dempster, Laird and Rubin prove that every generalized EM step does not decrease the likelihood (Theorem 1) (not read; unverified). The theorem above, an instance of the linked EM theorem for the label set of the AMICA model, is derived here.

## Sources

- J. A. Palmer, S. Makeig, K. Kreutz-Delgado and B. D. Rao, "Newton method for the ICA mixture model", *Proceedings of the IEEE International Conference on Acoustics, Speech and Signal Processing (ICASSP)*, 2008, 1805–1808, Section 2.1, Section 3.3 and Section 4, Equations (17)–(22), [doi:10.1109/ICASSP.2008.4517982](https://doi.org/10.1109/ICASSP.2008.4517982); authors' copy: <https://sccn.ucsd.edu/~jason/icassp08.pdf>.
- C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, Section 9.4, pp. 450–454; PDF: <https://www.microsoft.com/en-us/research/wp-content/uploads/2006/01/Bishop-Pattern-Recognition-and-Machine-Learning-2006.pdf>.
- A. P. Dempster, N. M. Laird and D. B. Rubin, "Maximum likelihood from incomplete data via the EM algorithm", *Journal of the Royal Statistical Society, Series B* 39(1) (1977), 1–38, Theorem 1, [doi:10.1111/j.2517-6161.1977.tb01600.x](https://doi.org/10.1111/j.2517-6161.1977.tb01600.x) (not read; unverified).
