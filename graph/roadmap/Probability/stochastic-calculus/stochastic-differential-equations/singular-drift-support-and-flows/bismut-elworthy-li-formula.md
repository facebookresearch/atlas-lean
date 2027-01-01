# Bismut-Elworthy-Li derivative formula

Under the derivative and ellipticity bounds below, the gradient of a diffusion semigroup can be written as an expectation involving a stochastic integral, without differentiating the test function.

**Theorem (Bismut–Elworthy–Li formula).** Let $b:\mathbb R^d\to\mathbb R^d$ and $\sigma:\mathbb R^d\to\mathbb R^{d\times d}$ be $C^2$ with bounded first and second derivatives, and suppose $\sigma(x)$ is invertible with $\sup_x\|\sigma(x)^{-1}\|<\infty$. Let $X_t(x)$ solve $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$, $X_0=x$, with derivative flow $J_t=D_xX_t(x)$, and let $P_tf(x)=\mathbb E f(X_t(x))$. Then for every bounded Borel $f:\mathbb R^d\to\mathbb R$ and $t>0$, $P_tf$ is differentiable and for all $x,v\in\mathbb R^d$,

$$D_x(P_tf)(x)\,v=\frac1t\,\mathbb E\Bigl[f(X_t(x))\int_0^t\bigl\langle\sigma(X_s(x))^{-1}J_sv,\,dB_s\bigr\rangle\Bigr].$$

## Expansion

First prove the formula for smooth f by differentiating under the expectation and applying the chain rule with the derivative flow. Rewrite the derivative as a Malliavin derivative in the direction of the Cameron-Martin path built from sigma^{-1} J v, and integrate by parts on Wiener space to move the derivative onto a stochastic integral. Average over time to obtain the factor 1/t. Extend to bounded measurable f by approximation, using the explicit bound on the right-hand side.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)
- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](../malliavin-calculus-and-rough-sdes/malliavin-derivative-and-sobolev-spaces.md)

## Proof depends on

- [Skorokhod divergence operator and Malliavin integration by parts](../malliavin-calculus-and-rough-sdes/skorokhod-divergence-and-malliavin-integration-by-parts.md)
- [Burkholder–Davis–Gundy inequalities for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/burkholder-davis-gundy-inequality.md)
- [Kunita's theorem on stochastic flows of diffeomorphisms](kunita-stochastic-flows-of-diffeomorphisms.md)

## Sources

- K. D. Elworthy and X.-M. Li, Formulae for the derivatives of heat semigroups, Journal of Functional Analysis 125 (1994), 252-286, <https://doi.org/10.1006/jfan.1994.1124>.
