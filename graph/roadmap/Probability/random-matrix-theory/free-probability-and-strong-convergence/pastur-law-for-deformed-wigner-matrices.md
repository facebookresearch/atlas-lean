# Pastur's law for deformed Wigner matrices

Adding a Wigner matrix to a deterministic Hermitian matrix produces, in the limit, the free convolution of the semicircle law with the deterministic spectrum, characterized by Pastur's self-consistent equation.

**Theorem (Pastur).** Let $W_n=(w_{jk})$ be an $n\times n$ random matrix, either real symmetric with real entries, or complex Hermitian with $Ew_{jk}^2=0$ for $j<k$, whose entries $w_{jk}$, $j\le k$, are independent with $Ew_{jk}=0$, $E|w_{jk}|^2=1$ for $j<k$, $\sup_{n,j}E|w_{jj}|^4<\infty$, and satisfying the Lindeberg condition for the off-diagonal entries

$$
\lim_{n\to\infty}\frac1{n^2}\sum_{1\le j<k\le n}E\Big[|w_{jk}|^2\mathbf 1\big\{|w_{jk}|>\tau\sqrt n\big\}\Big]=0\qquad\text{for every }\tau>0 .
$$

Let $A_n$ be deterministic Hermitian (real symmetric in the real case) matrices whose empirical spectral distributions converge weakly to a probability measure $\nu$, and let $H_n=n^{-1/2}W_n+A_n$. Then the empirical spectral distribution of $H_n$ converges almost surely to $\mu=\sigma\boxplus\nu$, where $\sigma$ is the standard semicircle law on $[-2,2]$. Its Stieltjes transform $m(z)=\int(x-z)^{-1}\mu(dx)$ is, for each $z\in\mathbb C^+$, the unique solution in $\mathbb C^+$ of

$$
m(z)=\int_{\mathbb{R}}\frac{\nu(dt)}{t-z-m(z)} .
$$

Biane showed that $\sigma\boxplus\nu$ is absolutely continuous with a continuous density, which is real analytic wherever positive.

## Expansion

First discard the diagonal: by the Hoffman-Wielandt inequality the squared $L^2$-Wasserstein distance between the empirical spectral distributions of $H_n$ and of $H_n-n^{-1/2}\operatorname{diag}(w_{jj})$ is at most $n^{-2}\sum_jw_{jj}^2$; since $E[(\sum_jw_{jj}^2)^2]=O(n^2)$ by the bounded fourth moments, $P(n^{-2}\sum_jw_{jj}^2>\varepsilon)=O(n^{-2})$, summable, so this distance tends to $0$ almost surely. Next replace each off-diagonal entry by $v_{jk}=w_{jk}\mathbf 1\{|w_{jk}|\le\tau\sqrt n\}-E[w_{jk}\mathbf 1\{|w_{jk}|\le\tau\sqrt n\}]$ (with $v_{kj}=\bar v_{jk}$); by the Lindeberg condition this changes the empirical spectral distribution by a vanishing rank or Hilbert-Schmidt perturbation, almost surely after letting $\tau\to0$. For the truncated matrix, apply the cumulant-expansion (generalized Stein) identity to resolvent entries without any change of basis. In the complex case both channels are kept: $E[v_{jk}\Phi]=E|v_{jk}|^2E[\partial_{\bar v}\Phi]+E[v_{jk}^2]E[\partial_v\Phi]+\text{error}$; the first gives Pastur's equation, while truncation spoils exact circularity but $|E v_{jk}^2|\le2E[|w_{jk}|^2\mathbf 1\{|w_{jk}|>\tau\sqrt n\}]$ (using $Ew_{jk}^2=0$), so with the resolvent bounds $\|R(z)\|\le(\operatorname{Im}z)^{-1}$ the $n^{-2}$-averaged contribution of the $\partial_v$ channel is bounded by a constant times $n^{-2}\sum_{j<k}E[|w_{jk}|^2\mathbf 1\{|w_{jk}|>\tau\sqrt n\}]\to0$ by the Lindeberg condition. In the real case one uses the ordinary derivative in the single independent symmetric entry $v_{jk}=v_{kj}$. Hence $Em_n(z)$ satisfies Pastur's equation up to $o(1)$; a martingale bounded-difference estimate gives $|m_n(z)-Em_n(z)|\to0$ almost surely; uniqueness in $\mathbb C^+$ identifies the limit, equal to $\sigma\boxplus\nu$ by subordination with $\omega(z)=z+m(z)$. Pages needed: the Hoffman-Wielandt comparison, the resolvent cumulant expansion and uniqueness of the self-consistent equation.

## Depends on

- [Wigner's semicircle law](../../high-dimensional-probability/wigner-s-semicircle-law/wigner-semicircle.md)
- [Semicircle distribution](../../high-dimensional-probability/wigner-s-semicircle-law/semicircle-law.md)
- [Free additive convolution and additivity of the analytic $R$-transform](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/free-additive-convolution-and-r-transform-additivity.md)

## Proof depends on

- [Wigner's semicircle law](../../high-dimensional-probability/wigner-s-semicircle-law/wigner-semicircle.md)
- [Semicircle distribution](../../high-dimensional-probability/wigner-s-semicircle-law/semicircle-law.md)
- [Free additive convolution and additivity of the analytic $R$-transform](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/free-additive-convolution-and-r-transform-additivity.md)
- [Stieltjes transforms and weak convergence](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)
- [Analytic subordination for free additive convolution](analytic-subordination-for-free-additive-convolution.md)

## Sources

- L. A. Pastur, On the spectrum of random matrices, Theoretical and Mathematical Physics 10 (1972), 67-74, main theorem, <https://doi.org/10.1007/BF01035768>
- P. Biane, On the free convolution with a semi-circular distribution, Indiana University Mathematics Journal 46(3) (1997), 705-718, <https://doi.org/10.1512/iumj.1997.46.1467>
- A. M. Khorunzhy, B. A. Khoruzhenko and L. A. Pastur, Asymptotic properties of large random matrices with independent entries, Journal of Mathematical Physics 37(10) (1996), 5033-5060, resolvent method for matrices with independent entries, <https://doi.org/10.1063/1.531589>
- L. Pastur and M. Shcherbina, Eigenvalue Distribution of Large Random Matrices, Mathematical Surveys and Monographs 171, American Mathematical Society (2011), Chapter 18 (Wigner Ensembles), <https://doi.org/10.1090/surv/171>
