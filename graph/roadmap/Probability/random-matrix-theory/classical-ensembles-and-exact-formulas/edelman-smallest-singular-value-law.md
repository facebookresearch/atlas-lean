# Edelman's law of the smallest singular value of Gaussian matrices

For n by n Gaussian matrices, n times the squared smallest singular value has an explicit limit law in the real case and is exactly exponential in the complex case, which governs the condition number.

**Theorem (Edelman).** Let $G_n$ be an $n\times n$ matrix with independent standard real Gaussian entries and $\sigma_{\min}(G_n)$ its smallest singular value. Then $n\,\sigma_{\min}(G_n)^2$ converges in distribution to the law $Y_{\mathbb R}$ on $(0,\infty)$ with density

$$
f(x)=\frac{1+\sqrt x}{2\sqrt x}\,e^{-(x/2+\sqrt x)} .
$$

If instead the entries are independent standard complex Gaussian ($E|g|^2=1$), then $n\,\sigma_{\min}(G_n)^2$ has exactly the exponential distribution $Y_{\mathbb C}$ with mean $1$ for every $n$. Since $\sigma_{\max}(G_n)/\sqrt n\to2$ in probability, Slutsky's lemma gives for the condition number $\kappa(G_n)=\sigma_{\max}/\sigma_{\min}$

$$
\frac{\kappa(G_n)}{n}\Rightarrow\frac{2}{\sqrt{Y}},
$$

with $Y=Y_{\mathbb R}$ or $Y=Y_{\mathbb C}$ in the real or complex case.

## Expansion

$\sigma_{\min}^2$ is the smallest eigenvalue of the Wishart matrix $G_n^*G_n$, a Laguerre ensemble with parameter $a=0$. In the complex case the hard-edge gap probability of the square Laguerre unitary ensemble factorizes exactly, giving $P(n\sigma_{\min}^2>x)=e^{-x}$. In the real case Edelman computes the exact distribution of the smallest eigenvalue of the real Wishart matrix through its joint eigenvalue density and evaluates the $n\to\infty$ limit. For the condition number, $\sigma_{\max}/\sqrt n\to2$ follows from the Gaussian upper tail bound for the largest singular value together with the Marchenko-Pastur law, and Slutsky's lemma combines the two limits. Pages needed: the Laguerre ensembles and the exact hard-edge gap probabilities.

## Depends on

- [Smallest singular value of a matrix](../../high-dimensional-probability/singularity-of-random-bernoulli-matrices/min.md)
- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)

## Proof depends on

- [Smallest singular value of a matrix](../../high-dimensional-probability/singularity-of-random-bernoulli-matrices/min.md)
- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Largest singular value of a standard Gaussian matrix](../../high-dimensional-probability/measure-real-sigma-max-ge-le.md)

## Sources

- A. Edelman, Eigenvalues and condition numbers of random matrices, SIAM Journal on Matrix Analysis and Applications 9(4) (1988), 543-560, smallest singular value theorems, <https://doi.org/10.1137/0609045>
