# Gaussian annulus comparison for spherical cavity integrals

For an integer $M\ge 1$, let $S_M=\{\varepsilon\in\mathbb R^M:\|\varepsilon\|^2=M\}$, let $\lambda_M$ be the uniform probability measure on $S_M$, and let $\nu_M$ be the law on $\mathbb R^M$ of $M$ independent standard Gaussian coordinates. Here $\|\cdot\|$ is the Euclidean norm and $\varepsilon\cdot z$ is the Euclidean inner product. For $\delta>0$, set $A_\delta=\{\varepsilon\in\mathbb R^M:M\le\|\varepsilon\|^2\le M(1+\delta)\}$.

**Lemma (Chen, §2, Lemma 2.2, (2.10), p. 5).** For every $z\in\mathbb R^M$,

$$
\int_{A_\delta} \exp(\varepsilon\cdot z)\,d\nu_M(\varepsilon)
\ge \nu_M(A_\delta)\int_{S_M}\exp(\varepsilon\cdot z)\,d\lambda_M(\varepsilon).
$$

## Sources

- W.-K. Chen, “The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models,” *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, §2, Lemma 2.2, (2.10), p. 5, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580).
