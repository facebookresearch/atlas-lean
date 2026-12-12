# Levy's conformal invariance of planar Brownian motion

A nonconstant analytic image of planar Brownian motion, run until it leaves the domain, is again planar Brownian motion after a random time change.

**Theorem (Lévy's conformal invariance).** Identify $\mathbb R^2$ with $\mathbb C$. Let $U\subseteq\mathbb C$ be a domain, $f:U\to\mathbb C$ a nonconstant analytic function, $z_0\in U$, and $B$ a planar Brownian motion started at $z_0$, with exit time $\tau_U=\inf\{t\ge0:B_t\notin U\}$. Define the continuous increasing process

$$\sigma(t)=\int_0^{t}|f'(B_s)|^2\,ds\qquad(0\le t<\tau_U),$$

and let $\sigma^{-1}$ be its right-continuous inverse on $[0,\sigma(\tau_U-))$. Then there is a planar Brownian motion $W$ started at $f(z_0)$, possibly defined on an enlarged probability space, such that $f(B_t)=W_{\sigma(t)}$ for all $0\le t<\tau_U$.

## Expansion

Write f(B) as a pair of continuous local martingales by Ito's formula, using that the real and imaginary parts of f are harmonic. Use the Cauchy-Riemann equations to show the two components have equal quadratic variation sigma(t) and zero covariation. Apply the time-change theorem for such conformal local martingales, which reduces to Levy's characterization of planar Brownian motion. When sigma(tau_U-) is finite, extend W beyond it with an independent Brownian motion.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Lévy's characterization of multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)
- [Multidimensional Itô formula and covariation](../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Sources

- P. Morters and Y. Peres, Brownian Motion, Cambridge University Press (2010), Chapter 7, Section 7.2, <https://doi.org/10.1017/CBO9780511750489>.
- D. Revuz and M. Yor, Continuous Martingales and Brownian Motion, 3rd ed., Springer (1999), Chapter V, Section 2, <https://doi.org/10.1007/978-3-662-06400-9>.
