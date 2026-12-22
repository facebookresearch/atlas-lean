# Maximum post-change log-likelihood ratio for independent observations

Under $\mathbb P_\nu$, let $X_1,X_2,\ldots$ be independent with density $f_0$ before observation $\nu$ and density $f_1$ from $\nu$ on. Suppose the Kullback–Leibler information

$$
K=\int f_1\log(f_1/f_0)\,d\mu
$$

is positive and finite, where $\mu$ is the common reference measure. For integers $\nu\ge 1$ and $r\ge 0$ put

$$
R_{\nu,r}=\sum_{i=\nu}^{\nu+r-1}\log\frac{f_1(X_i)}{f_0(X_i)},\qquad R_{\nu,0}=0.
$$

For every $\varepsilon>0$, as the positive integer $M$ tends to infinity,

$$
\sup_{\nu\ge 1}\mathbb P_\nu\left(\max_{0\le r\le M}R_{\nu,r}\ge (1+\varepsilon)KM\right)
=\mathbb P_1\left(\max_{0\le r\le M}R_{1,r}\ge (1+\varepsilon)KM\right)\longrightarrow 0.
$$

## Depends on

- [Law of the observations with a change point](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/change-point-law.md)

## Proof depends on

- [Strong law of large numbers from the ergodic theorem](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

## Sources

- J. Bartroff and A. G. Tartakovsky, *Beyond boundaries: Gary Lorden's groundbreaking contributions to sequential analysis*, [arXiv:2403.18782v2](https://arxiv.org/abs/2403.18782v2) (2024), §3, (52) and (62), pp. 29 and 32. Their change index counts the observations before the change, so it is $\nu-1$ here; $r$ counts summands.
