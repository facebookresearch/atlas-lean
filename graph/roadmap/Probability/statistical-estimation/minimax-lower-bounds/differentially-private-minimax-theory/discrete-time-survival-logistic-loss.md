# Per-patient logistic loss for discrete-time survival

Let $q,a,p$ be positive integers. In each period $1\le s\le q$, let $A_s\in\mathbb R^a$ be the fixed vector of baseline-hazard basis values, common to all patients. A record $d=(x,\delta,t)$ consists of a covariate vector $x\in\mathbb R^p$ with Euclidean norm at most one, an observed period $t\in\{1,\ldots,q\}$, and an indicator $\delta\in\{0,1\}$ that is one for failure in period $t$ and zero for right censoring after survival through period $t$. Write $z_s(x)=(A_s,x)\in\mathbb R^{a+p}$ for concatenation, and let $f\in\mathbb R^{a+p}$ be the coefficient vector. With $y=2\delta-1$, $\varphi(u)=\log(1+\exp(-u))$, and $\langle\cdot,\cdot\rangle$ the Euclidean inner product, the per-patient negative log-likelihood for the logit hazard model is

$$
\ell(f;d)=\varphi\bigl(y\langle f,z_t(x)\rangle\bigr)+\sum_{s=1}^{t-1}\varphi\bigl(-\langle f,z_s(x)\rangle\bigr).
$$

The sum is zero when $t=1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. T. Nguyên and S. C. Hui, "Differentially Private Regression for Discrete-Time Survival Analysis", Proceedings of the ACM Conference on Information and Knowledge Management (CIKM 2017), doi:10.1145/3132847.3132928, arXiv:1708.07436v2, Sections 2.2 and 3.1–3.3, equation (3), manuscript p. 6.
