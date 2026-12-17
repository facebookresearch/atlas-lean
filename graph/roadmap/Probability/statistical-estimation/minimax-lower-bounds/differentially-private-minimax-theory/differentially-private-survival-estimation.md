# Differentially private Kaplan–Meier and discrete-time survival estimation mechanisms

In right-censored survival analysis over $T$ discrete time units, combining $\varepsilon_1$-DP event-stream partitioning, $\varepsilon_2$-DP binary-tree continual counting (prefix-count noise growing polylogarithmically in the number $K$ of partitions), and isotonic post-processing yields an $(\varepsilon_1 + \varepsilon_2)$-DP Kaplan–Meier curve, alongside private discrete-time survival regression.

Let $S = (e_1, \dots, e_T)$ be a chronological right-censored event stream of $n$ patients over $T \ge 1$ discrete time points, where $e_t = (c_t, u_t, t)$ records the numbers of censored ($c_t$) and uncensored ($u_t$) events at time $t$, and two prefix streams $S_t, S'_t$ are **neighboring** if they differ by at most one patient event ($\sum_{s \le t}(|c_s - c'_s| + |u_s - u'_s|) \le 1$).

1. **Three-stage $\varepsilon$-DP Kaplan–Meier mechanism (Bonomi, Jiang, and Ohno-Machado 2020; Chan, Shi, and Song 2011).** Fix $\varepsilon > 0$ and split $\varepsilon = \varepsilon_1 + \varepsilon_2$ ($\varepsilon_1, \varepsilon_2 > 0$):
   - **Data partitioning ($\varepsilon_1$-DP):** compress the stream $S$ into $K \le T$ variable-length partitions sealed when noisy cumulative counts exceed a perturbed threshold $\Theta$, guaranteeing $\varepsilon_1$-DP under neighboring streams.
   - **Binary-tree continual counting ($\varepsilon_2$-DP):** release noisy cumulative uncensored and censored counts $\hat{u}_i, \hat{c}_i$ over the $K$ partitions using the Chan–Shi–Song binary-tree mechanism, so that the perturbation noise of every prefix count grows polylogarithmically with $K$ (Bonomi, Jiang, and Ohno-Machado 2020, Materials and Methods), and plugging $(\hat{u}_i, \hat{c}_i)$ into the product-limit recursion yields a noisy Kaplan–Meier curve.
   - **Isotonic post-processing:** project the noisy curve onto nonincreasing functions in $[0, 1]$ via isotonic regression. By sequential composition and post-processing immunity, the released curve satisfies $\varepsilon$-differential privacy.

2. **Differentially private discrete-time survival regression (Nguyên and Hui 2017).** Expanding patient-level right-censored records $(T_i, \Delta_i, X_i)$ into discrete-time hazard indicators over $T$ periods allows regularized logistic discrete-time survival regression (with the logit link, Sections 3.3–4.1) to be privatized via output or objective perturbation calibrated to the per-patient gradient sensitivity (proportional to the maximum number of at-risk periods per patient and the covariate norm bound).

## Depends on


- [Differential privacy](../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)
- [Kaplan–Meier survival estimator](../../../nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/kaplan-meier-estimator/km-survival.md)
- [Per-patient logistic loss for discrete-time survival](discrete-time-survival-logistic-loss.md)

## Proof depends on


- [Differential privacy](../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)
- [Kaplan–Meier survival estimator](../../../nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/kaplan-meier-estimator/km-survival.md)
- [Patient-level gradient sensitivity of logistic survival loss](survival-loss-gradient-sensitivity.md)
- [Differential privacy of output perturbation for logistic survival regression](survival-output-perturbation-privacy.md)

## Expansion

1. **Binary-tree continual counting (Chan, Shi, and Song 2011, Theorem 3.5).** Establish $\varepsilon_2$-differential privacy for the binary-tree Laplace release over $K$ intervals and for $K\ge 2$ and $0<\beta\le 1/2$ the error bound for each fixed prefix $O(\varepsilon_2^{-1}\log^{3/2}K\,\log(1/\beta))$ with probability at least $1-\beta$. For a simultaneous bound, use $\beta/K$ in the fixed-prefix estimate and take a union bound.
2. **Kaplan–Meier privacy and isotonic stability (Bonomi, Jiang, and Ohno-Machado 2020, Materials and Methods).** Verify $\varepsilon_1$-differential privacy of the sparse-vector noisy-threshold partitioning, $(\varepsilon_1+\varepsilon_2)$-differential privacy of the composed three-stage release, and $L^\infty$ non-expansiveness of isotonic projection onto the nonincreasing vectors in $[0,1]^K$.
3. **Patient-level sensitivity and regression privacy (Nguyên and Hui 2017, Sections 3.3 and 4).** The logistic loss, gradient bound for one replacement with up to $T$ period rows per patient, and regularized minimizer bound give pure $\varepsilon$-differential privacy for exact output perturbation. This implies $(\varepsilon,\delta)$-differential privacy for every $0\le\delta<1$ under the same replacement relation. The objective-perturbation branch still requires a privacy argument for the perturbed minimizer, including a justified Jacobian determinant-ratio bound.

## Sources

- L. Bonomi, X. Jiang, and L. Ohno-Machado, *Protecting patient privacy in survival analyses*, Journal of the American Medical Informatics Association 27 (2020), 366–375, [DOI:10.1093/jamia/ocz195](https://doi.org/10.1093/jamia/ocz195) ([PMC7025359](https://pmc.ncbi.nlm.nih.gov/articles/PMC7025359/)), Materials and Methods.
- T.-H. H. Chan, E. Shi, and D. Song, *Private and continual release of statistics*, ACM Transactions on Information and System Security 14 (2011), Article 26, [DOI:10.1145/2043621.2043626](https://doi.org/10.1145/2043621.2043626) ([IACR ePrint 2010/076](https://eprint.iacr.org/2010/076)), Section 3, Theorem 3.5.
- T. T. Nguyên and S. C. Hui, *Differentially private regression for discrete-time survival analysis*, Proceedings of the 2017 ACM on Conference on Information and Knowledge Management (CIKM 2017), 1199–1208, [DOI:10.1145/3132847.3132928](https://doi.org/10.1145/3132847.3132928) ([arXiv:1708.07436](https://arxiv.org/abs/1708.07436)), Section 3 and Section 4.
