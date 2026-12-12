# Bahadur-Rao exact large deviation asymptotics

For non-lattice i.i.d. sums, the probability that the sample mean exceeds a level above its mean equals the Cramér exponential factor times an explicit Gaussian-type prefactor, up to a factor tending to one.

**Theorem (Bahadur and Ranga Rao).** Let $X_1,X_2,\dots$ be independent identically distributed real random variables with non-lattice law, $\Lambda(\lambda)=\log Ee^{\lambda X_1}$, $\Lambda^*$ its Legendre transform, and $\hat S_n=n^{-1}\sum_{i\le n}X_i$. Let $q>EX_1$ and suppose there is $\lambda_q$ in the interior of $\{\lambda:\Lambda(\lambda)<\infty\}$ with $\Lambda'(\lambda_q)=q$; set $\sigma_q^2=\Lambda''(\lambda_q)$. Then

$$
P\big(\hat S_n\ge q\big)=\frac{1+o(1)}{\lambda_q\sigma_q\sqrt{2\pi n}}\,e^{-n\Lambda^*(q)}\qquad(n\to\infty),
$$

where $\Lambda^*(q)=\lambda_qq-\Lambda(\lambda_q)$. For lattice laws an analogous formula holds with an explicit periodic correction factor.

## Expansion

Under the exponentially tilted law $\tilde P$ with $d\tilde P/dP=e^{\lambda_qX_1-\Lambda(\lambda_q)}$ per coordinate, the summands have mean $q$ and variance $\sigma_q^2$, and $P(\hat S_n\ge q)=e^{-n\Lambda^*(q)}\tilde E[e^{-\lambda_q\sqrt n\,\sigma_qW_n}\mathbf 1\{W_n\ge0\}]$ with $W_n=\sqrt n(\hat S_n-q)/\sigma_q$. A non-lattice local limit theorem, or an Edgeworth-type estimate, for $W_n$ under $\tilde P$ shows the expectation is $(1+o(1))(\lambda_q\sigma_q\sqrt{2\pi n})^{-1}$. Pages needed: exponential tilting and the local limit estimate under the tilted law.

## Depends on

- [Cramér's theorem in ℝᵈ](../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)
- [Legendre transform](../legendre-transform/legendre-transform.md)

## Proof depends on

- [Cramér's theorem in ℝᵈ](../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)
- [Legendre transform](../legendre-transform/legendre-transform.md)
- [Tilted measures](../tilted-large-deviation-principle/tilted-measure.md)

## Sources

- R. R. Bahadur and R. Ranga Rao, On deviations of the sample mean, Annals of Mathematical Statistics 31(4) (1960), 1015-1027, main theorem, <https://doi.org/10.1214/aoms/1177705674>
- A. Dembo and O. Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Applications of Mathematics 38, Springer (1998), Chapter 3 (Applications - The Finite Dimensional Case), Theorem 3.7.4, <https://doi.org/10.1007/978-1-4612-5320-4>
