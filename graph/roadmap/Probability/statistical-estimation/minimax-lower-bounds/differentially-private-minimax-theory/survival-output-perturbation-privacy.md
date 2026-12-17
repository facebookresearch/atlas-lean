# Differential privacy of output perturbation for logistic survival regression

Fix the period basis vectors in the per-patient logistic survival loss, an integer $n\ge 1$, a regularization parameter $\Lambda>0$, and a privacy budget $\varepsilon>0$. Two ordered datasets of $n$ admissible patient records are neighbors if they differ at exactly one record. For $D=(d_1,\ldots,d_n)$, let $f_D$ be the exact minimizer over $\mathbb R^{a+p}$ of $n^{-1}\sum_{i=1}^n\ell(f;d_i)+(\Lambda/2)\|f\|_2^2$. Set

$$
\tau=\frac{\displaystyle\sum_{s=1}^q\sqrt{\|A_s\|_2^2+4}+\displaystyle\max_{1\le s\le q}\sqrt{4\|A_s\|_2^2+4}}{n\Lambda}.
$$

Let $Z\in\mathbb R^{a+p}$ have Lebesgue density proportional to $\exp(-\varepsilon\|z\|_2/\tau)$, sampled independently of the dataset. The mechanism releasing $f_D+Z$ is pure $\varepsilon$-differentially private for this replacement relation.

## Depends on

- [Per-patient logistic loss for discrete-time survival](discrete-time-survival-logistic-loss.md)
- [Differential privacy](../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)

## Proof depends on

- [Patient-level sensitivity of the regularized survival minimizer](regularized-survival-minimizer-sensitivity.md)

## Sources

- T. T. Nguyên and S. C. Hui, "Differentially Private Regression for Discrete-Time Survival Analysis", Proceedings of the ACM Conference on Information and Knowledge Management (CIKM 2017), doi:10.1145/3132847.3132928, arXiv:1708.07436v2, Section 4.1, Algorithm 1 and Theorem 4.1, manuscript pp. 7–9.
