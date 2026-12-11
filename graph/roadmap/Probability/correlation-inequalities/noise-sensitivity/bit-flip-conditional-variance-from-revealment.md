# Conditional variance under independent bit flips

Let $X$ be uniform on a finite Boolean cube, let $f$ be real-valued on that cube, and obtain $Y$ from $X$ by independently flipping each bit with probability $\varepsilon\in(0,1/2]$. Write $\rho=1-2\varepsilon$ and $W_k(f)=\sum_{|S|=k}\widehat f(S)^2$ for the level-$k$ Fourier weight in the uniform Walsh basis. Then

$$N(f,\varepsilon):=\operatorname{Var}(\mathbb E[f(Y)\mid X])=\sum_{k\ge1}\rho^{2k}W_k(f).$$

If a randomized algorithm determining $f$ has revealment $\delta$ as in the [Schramm–Steif level bound](schramm-steif-revealment-fourier-level-bound.md), then

$$N(f,\varepsilon)\le\delta\|f\|_2^2\frac{\rho^2}{(1-\rho^2)^2}\le\frac{\delta\|f\|_2^2}{4\varepsilon^2}.$$

For an indicator $f=\mathbf1_A$, this is the variance of the conditional probability that $Y\in A$. The multiplier for a one-step covariance with $f(X)$ is $\rho^k$, not $\rho^{2k}$. Also, resampling uniformly with probability $2\varepsilon$ gives the same kernel as flipping with probability $\varepsilon$.

## Depends on

- [Walsh–Fourier coefficients](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)
- [Schramm–Steif revealment bound for a Fourier level](schramm-steif-revealment-fourier-level-bound.md) (the decision algorithm and its revealment)

## Proof depends on

- [Fourier inversion on the Boolean cube](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-expansion.md)
- [Noise operator is diagonal in the Walsh basis](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-noise-op-fourier.md)
- [Parseval's identity on the Boolean cube](../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-parseval.md)
- [Schramm–Steif revealment bound for a Fourier level](schramm-steif-revealment-fourier-level-bound.md)

## Proof sketch

Conditioning on $X$ applies the noise operator $T_\rho$. Removing the constant coefficient and taking the squared $L^2$ norm squares the eigenvalues $\rho^k$. Bound each $W_k(f)$ by $k\delta\|f\|_2^2$ and extend the sum to all positive levels with nonnegative terms. Sum $\sum_{k\ge1}kx^k=x/(1-x)^2$ at $x=\rho^2$ and use $1-\rho^2=4\varepsilon(1-\varepsilon)\ge2\varepsilon$.

## Sources

- O. Schramm and J. E. Steif, [*Quantitative noise sensitivity and exceptional times for percolation*](https://doi.org/10.4007/annals.2010.171.619), Ann. of Math. (2) 171 (2010), 619–672, §2.1, equation (2.1), the geometric-series estimate in the proof of Theorem 1.7, and §5, equation (5.2), for the covariance and noise conventions; [arXiv:math/0504586](https://arxiv.org/abs/math/0504586).
