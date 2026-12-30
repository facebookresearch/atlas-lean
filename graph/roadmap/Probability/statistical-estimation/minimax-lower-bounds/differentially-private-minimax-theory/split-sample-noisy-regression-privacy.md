# Distribution-free privacy of the clipped split-sample regression algorithm

For every choice of parameters in the clipped split-sample noisy regression procedure, the output is centrally $(\varepsilon,\delta)$-differentially private under replacement of one record. Specifically, writing $\beta^T(D)$ for the randomized output on input $D$, every ordered pair of inputs $D,D'$ differing at one index and every Borel set $S\subseteq\mathbb R^d$ satisfy

$$
\Pr\{\beta^T(D)\in S\}\le e^\varepsilon\Pr\{\beta^T(D')\in S\}+\delta.
$$

The probabilities are over the choice of blocks and the Gaussian draws. No sampling assumption on the input records is needed, and the bound uses the same parameters as the update, without multiplying them by $T$.

## Depends on

- [Clipped split-sample noisy gradient descent for linear regression](split-sample-noisy-regression-update.md)

## Proof depends on

None.

## Sources

- T. T. Cai, Y. Wang, and L. Zhang, *The cost of privacy: Rates of convergence for parameter estimation with differential privacy*, arXiv:1902.04495v6 (2026), Section 4.2, Lemma 4.2, and Appendix A.5, pp. 37–38; revision of *The cost of privacy: Optimal rates of convergence for parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850, doi:10.1214/21-AOS2058.
