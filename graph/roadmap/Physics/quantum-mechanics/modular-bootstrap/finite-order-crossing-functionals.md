# Compactly supported temperature distributions give odd radial functionals

**Lemma (Claude, Lemma 2.6).** Fix $c\ge40$, put $a=(c-1)/12$, and let $V$ be the Cardy weight at charge $c$. Let $\omega$ be a real distribution of finite order with compact support in the temperature variable $\beta\in(0,\infty)$. For real $t$, set

$$
g(t)=\omega\bigl[\beta\mapsto\Xi_\beta(t)\bigr],\qquad \Xi_\beta(t)=e^{-2\pi\beta t}-\beta^{-1}e^{-2\pi t/\beta}.
$$

Then the restriction of $g$ to $[0,\infty)$ is continuous and integrable, satisfies $\widehat g=-g$ for the planar radial transform, and has finite mass $\int_0^\infty |g(t)|V(t)\,dt$. Its values below zero are recovered by

$$
g(-\alpha)=-2\pi\int_0^\infty g(t)K_\alpha(t)\,dt,\qquad 0\le\alpha\le a,
$$

where $K_\alpha(t)=I_0(4\pi\sqrt{\alpha t})$ and $I_0$ is the modified Bessel function of order zero. In particular, the conclusions hold for every finite combination of the odd Laguerre functions $L_{2k-1}(4\pi t)e^{-2\pi t}$, where $L_j$ is the Laguerre polynomial of degree $j$ and $k\ge1$.

**Proof.** Choose $0<\beta_-<\beta_+$ so that the support of $\omega$ lies in $(\beta_-,\beta_+)$. If $N$ is its order, the $\beta$-derivatives of $\Xi_\beta(t)$ through order $N$ on this interval are bounded for $t\ge0$ by a constant times $(1+t)^N e^{-2\pi\min(\beta_-,1/\beta_+)t}$. The distribution estimate, applied with a cutoff equal to one near the support, gives the same type of bound for $g$. Smooth dependence of the kernel on $t$ gives continuity. The bound gives integrability with and without the Cardy weight, since $V(t)\le 2e^{4\pi\sqrt{at}}$. The derivative bounds allow $\omega$ to commute with the radial transform, under which $\widehat{\Xi_\beta}=-\Xi_\beta$ by the Gaussian transform (2.8). For the below-threshold values, applying the Laplace identity (2.11) to the two Gaussians gives $-2\pi\int_0^\infty \Xi_\beta(t)K_\alpha(t)\,dt=\Xi_\beta(-\alpha)$. The same derivative bounds justify applying $\omega$ under this integral. Finally, the finite odd Laguerre combinations in (2.6) are derivative functionals supported at $\beta=1$.

## Depends on

- [Planar radial Fourier transform in the shifted-dimension variable](radial-j0-transform.md)
- [The Cardy weight and its transforms](cardy-weight-laplace-transforms.md)

## Sources

- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [§2.2, equations (2.4) and (2.6), p. 9](https://hexagonmath.org/pdf/2611.00174v1#page=9), and [§2.3, equations (2.8)–(2.10), p. 10](https://hexagonmath.org/pdf/2611.00174v1#page=10).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [§2.4, equation (2.11), p. 11](https://hexagonmath.org/pdf/2611.00174v1#page=11), and [§2.6, Lemma 2.6 and its proof, p. 14](https://hexagonmath.org/pdf/2611.00174v1#page=14).
