# Daniels' saddlepoint approximation for the density of a mean

The density of a sample mean can be approximated with relative error $O(1/n)$, uniformly over compact sets of attainable means, by exponential tilting at the saddlepoint of the cumulant generating function.

**Theorem (Daniels).** Let $X_1, X_2, \dots$ be i.i.d. real random variables whose moment generating function is finite on a maximal open interval $(a, b) \ni 0$ (with $-\infty \le a < 0 < b \le \infty$), with cumulant generating function $K(s) = \log \mathbb{E} e^{s X_1}$ on $(a, b)$, and assume $X_1$ is nondegenerate and that for some $\nu \ge 1$ the integrals $\int_{\mathbb{R}} |\mathbb{E} e^{(s + it) X_1}|^\nu\, dt$ are finite and bounded for $s$ in compact subsets of $(a, b)$. Let $\mathcal{I} = K'((a, b))$, an open interval. For $x \in \mathcal{I}$ let $\hat s = \hat s(x) \in (a, b)$ be the unique solution of $K'(\hat s) = x$. Then for $n \ge \nu$ the mean $\bar X_n$ has a continuous density $f_n$ and

$$
f_n(x) = \Bigl( \frac{n}{2\pi K''(\hat s)} \Bigr)^{1/2} \exp\bigl\{ n \bigl( K(\hat s) - \hat s x \bigr) \bigr\} \bigl( 1 + O(n^{-1}) \bigr)
$$

uniformly for $x$ in compact subsets of $\mathcal{I}$.

## Expansion

Formalization needs: strict convexity of $K$ on $(a, b)$, so $K'$ is a smooth increasing bijection from $(a, b)$ onto the open interval $\mathcal{I}$, which may be strictly smaller than the interior of the convex support (a saddlepoint need not exist for every interior point of the support); the exponentially tilted laws $dP_s/dP = e^{sX - K(s)}$ and the identity $f_n(x) = e^{n(K(s) - s x)} f_{n,s}(x)$; a uniform local Edgeworth expansion (via Fourier inversion using the integrability hypothesis, which holds for the tilted characteristic functions uniformly in $s$ on compacts) giving $f_{n,s}(K'(s)) = (n/(2\pi K''(s)))^{1/2}(1 + O(1/n))$ uniformly in $s$ on compact subsets of $(a,b)$; and the choice $s = \hat s(x)$.

## Depends on

None.

## Proof depends on

- [Local De Moivre–Laplace theorem for $p = 1/2$](../../central-limit-theorems/local-de-moivre-laplace-theorem/local-de-moivre-laplace-half.md)

## Sources

- H. E. Daniels, "Saddlepoint approximations in statistics", *The Annals of Mathematical Statistics*, 1954, Section 2, <https://doi.org/10.1214/aoms/1177728652>.
