# Patient-level sensitivity of the regularized survival minimizer

Fix the period basis vectors in the per-patient logistic survival loss, an integer $n\ge 1$, and a regularization parameter $\Lambda>0$. For an ordered dataset $D=(d_1,\ldots,d_n)$ of admissible patient records, let $f_D$ be the unique minimizer over $\mathbb R^{a+p}$ of

$$
J_D(f)=\frac{1}{n}\sum_{i=1}^n\ell(f;d_i)+\frac{\Lambda}{2}\|f\|_2^2.
$$

If $D'$ is obtained by replacing exactly one record of $D$, then the Euclidean distance between the minimizers satisfies

$$
\|f_D-f_{D'}\|_2\le\frac{\displaystyle\sum_{s=1}^q\sqrt{\|A_s\|_2^2+4}+\displaystyle\max_{1\le s\le q}\sqrt{4\|A_s\|_2^2+4}}{n\Lambda}.
$$

## Depends on

- [Per-patient logistic loss for discrete-time survival](discrete-time-survival-logistic-loss.md)

## Proof depends on

- [Patient-level gradient sensitivity of logistic survival loss](survival-loss-gradient-sensitivity.md)

## Sources

- T. T. Nguyên and S. C. Hui, "Differentially Private Regression for Discrete-Time Survival Analysis", Proceedings of the ACM Conference on Information and Knowledge Management (CIKM 2017), doi:10.1145/3132847.3132928, arXiv:1708.07436v2, Sections 4.1–4.1.2, equation (5) and Lemma 4.3, manuscript pp. 7–9.
