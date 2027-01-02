# Change of measure for an alarm in a short window

Let $\mathcal F_i=\sigma(X_1,\ldots,X_i)$ with $\mathcal F_0$ trivial. Under $\mathbb P_\infty$ the conditional density of $X_i$ given $\mathcal F_{i-1}$ is $f_{0,i}$. Under $\mathbb P_\nu$ it is $f_{0,i}$ for $i<\nu$ and $f_{1,i}$ for $i\ge\nu$, where $\nu\ge 1$ is an integer. The two densities at each step use the same reference measure. Write

$$
S_{\nu,k}=\sum_{i=\nu}^{k}\log\frac{f_{1,i}(X_i\mid X_1,\ldots,X_{i-1})}{f_{0,i}(X_i\mid X_1,\ldots,X_{i-1})},\qquad k\ge\nu.
$$

Under $\mathbb P_\nu$ a positive numerator over a zero denominator gives $+\infty$; the numerator is positive almost surely.

Let $T$ be an observation stopping time with values in $\{1,2,\ldots\}\cup\{\infty\}$ and $\mathbb P_\infty(T\ge\nu)>0$. For real $L,V>0$, the two parts of the alarm probability conditional on survival satisfy

$$
\mathbb P_\nu(T<\nu+L,\ S_{\nu,T}<V\mid T\ge\nu)
\le e^V\,\mathbb P_\infty(T<\nu+L\mid T\ge\nu)
$$

and

$$
\mathbb P_\nu(T<\nu+L,\ S_{\nu,T}\ge V\mid T\ge\nu)
\le \operatorname*{ess\,sup}\mathbb P_\nu\left(
\max_{0\le t\le L} S_{\nu,\nu+t}\ge V\mid\mathcal F_{\nu-1}\right).
$$

The maximum is over integer offsets, and the stopped sum is used only for $\nu\le T<\nu+L$. The cutoffs for information rate $I>0$, run-length target $\gamma>1$ and $0<\delta<1$ are

$$
L=(1-\delta)\frac{\log\gamma}{I},\qquad V=(1-\delta^2)\log\gamma,\qquad e^V=\gamma^{1-\delta^2}.
$$

## Depends on

- [Filtration of the first $n$ observations](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/observation-filtration.md)

## Proof depends on

None.

## Sources

- V. V. Veeravalli and T. Banerjee, *Quickest Change Detection*, [arXiv:1210.5552v1](https://arxiv.org/abs/1210.5552v1) (2012), §IV-C, p. 32 (conditional densities) and proof of Theorem 4.3, pp. 34–35 (split at the stopped sum, the two bounds and the choices of $L_\alpha,V_\alpha$ with $\alpha=1/\gamma$).
