# Savage-Dickey density ratio for nested Bayes factors

For a point null nested in a larger model, the Bayes factor equals the ratio of the posterior to the prior density of the tested parameter at the null value, when the priors are compatible.

**Theorem (Dickey; Verdinelli–Wasserman).** Let $(\Psi,\lambda_\Psi)$ and $(\Phi,\lambda_\Phi)$ be $\sigma$-finite measure spaces, $\psi_0\in\Psi$, and let $f(x\mid\psi,\phi)\ge0$ be jointly measurable in $(\psi,\phi)$ for fixed data $x$. Under $H_1$ let the prior have density $\pi_1(\psi,\phi)$ with respect to $\lambda_\Psi\otimes\lambda_\Phi$, and under $H_0:\psi=\psi_0$ let it have density $\pi_0(\phi)$ with respect to $\lambda_\Phi$. Fix the following versions, defined pointwise at $\psi_0$ by integration:

$$
p_1(\psi_0)=\int\pi_1(\psi_0,\phi)\,d\phi,\quad p_1(\psi_0\mid x)=\frac{\int f(x\mid\psi_0,\phi)\pi_1(\psi_0,\phi)\,d\phi}{m_1(x)},\quad m_i(x)=\int f\,\pi_i ,
$$

and assume $0<p_1(\psi_0)<\infty$ and $0<m_0(x),m_1(x)<\infty$.

1. If $\pi_1(\psi_0,\phi)=p_1(\psi_0)\,\pi_0(\phi)$ for every $\phi$ (the conditional prior of $\phi$ given $\psi=\psi_0$ under $H_1$, in this version, equals the $H_0$ prior), then

$$
B_{01}(x)=\frac{m_0(x)}{m_1(x)}=\frac{p_1(\psi_0\mid x)}{p_1(\psi_0)} .
$$

2. Without this condition, if $\pi_1(\psi_0,\phi)>0$ whenever $\pi_0(\phi)f(x\mid\psi_0,\phi)>0$ and $0<\int f(x\mid\psi_0,\phi)\pi_1(\psi_0,\phi)\,d\phi<\infty$, then

$$
B_{01}(x)=\frac{p_1(\psi_0\mid x)}{p_1(\psi_0)}\int_{\{\phi:\,\pi_1(\psi_0,\phi)>0\}}\frac{\pi_0(\phi)\,p_1(\psi_0)}{\pi_1(\psi_0,\phi)}\,\pi_1(\phi\mid\psi_0,x)\,d\phi,\qquad \pi_1(\phi\mid\psi_0,x)=\frac{f(x\mid\psi_0,\phi)\pi_1(\psi_0,\phi)}{\int f(x\mid\psi_0,\phi')\pi_1(\psi_0,\phi')\,d\phi'} .
$$

The identities are about these particular versions: when $\lambda_\Psi(\{\psi_0\})=0$, the density $\pi_1$ can be changed on the slice $\psi=\psi_0$ without changing the law under $H_1$, so the formula has content only once the slice values of the joint prior density and of the likelihood are fixed and used consistently on both sides. When $\pi_1$ and $f$ are continuous in $\psi$ and, for $\psi$ near $\psi_0$, both $\pi_1$ and $f\pi_1$ are dominated by functions of $\phi$ that are integrable, these versions are the continuous ones.

## Expansion

Both parts are one-line computations from the definitions. For part 1, substitute $\pi_1(\psi_0,\phi)=p_1(\psi_0)\pi_0(\phi)$ into the numerator of $p_1(\psi_0\mid x)$ to get $p_1(\psi_0\mid x)=p_1(\psi_0)m_0(x)/m_1(x)$. For part 2, multiply and divide by $\pi_1(\psi_0,\phi)$ inside $m_0(x)=\int f(x\mid\psi_0,\phi)\pi_0(\phi)\,d\phi$ on the set where $\pi_1(\psi_0,\phi)>0$, which carries the integrand by the support condition, and recognize the conditional posterior density.

## Depends on

- [Bayes posterior](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/bayes-posterior.md)

## Proof depends on

- [Bayes posterior](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/bayes-posterior.md)

## Sources

- J. M. Dickey, *The weighted likelihood ratio, linear hypotheses on normal location parameters*, Annals of Mathematical Statistics 42(1) (1971), 204–223, <https://doi.org/10.1214/aoms/1177693507>.
- I. Verdinelli and L. Wasserman, *Computing Bayes factors using a generalization of the Savage–Dickey density ratio*, Journal of the American Statistical Association 90(430) (1995), 614–618, <https://doi.org/10.1080/01621459.1995.10476554>.
