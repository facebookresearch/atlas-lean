# Strict slowing of macroscopic diffusion by a non-constant periodic potential

By the Cauchy–Schwarz inequality applied to the Lifson–Jackson formula, any smooth $1$-periodic potential satisfies $D_{\mathrm{eff}} \le 1$, with strict inequality $D_{\mathrm{eff}} < 1$ if and only if $V$ is non-constant.

Let $V \in C^\infty(\mathbb{T}^1, \mathbb{R})$ be a smooth $1$-periodic potential, and let $D_{\mathrm{eff}} = \bigl(\int_0^1 e^{V(y)}\,dy \int_0^1 e^{-V(y)}\,dy\bigr)^{-1}$ be the homogenized effective diffusivity of $dX^\varepsilon_t = -\varepsilon^{-1} V'(X^\varepsilon_t/\varepsilon)\,dt + \sqrt{2}\,dW_t$, normalized so that the free diffusion ($V$ constant) has diffusivity $1$.

**Theorem (Energetic trapping strictly slows macroscopic diffusion).** For every $V \in C^\infty(\mathbb{T}^1, \mathbb{R})$,

$$
0 < D_{\mathrm{eff}} \le 1,
$$

and equality $D_{\mathrm{eff}} = 1$ holds if and only if $V$ is constant on $\mathbb{T}^1$. Equivalently, whenever $V$ is non-constant, $D_{\mathrm{eff}} < 1$ strictly.

*Proof outline.* Apply Cauchy–Schwarz in $L^2([0, 1], dy)$ to the strictly positive smooth functions $f(y) = e^{V(y)/2}$ and $g(y) = e^{-V(y)/2}$:

$$
1 = \left(\int_0^1 1\, dy\right)^2 = \left(\int_0^1 e^{V(y)/2} e^{-V(y)/2}\, dy\right)^2 \le \left(\int_0^1 e^{V(y)}\, dy\right)\left(\int_0^1 e^{-V(y)}\, dy\right) = \frac{1}{D_{\mathrm{eff}}}.
$$

Because $f$ and $g$ are continuous and strictly positive, equality holds in Cauchy–Schwarz if and only if $f/g = e^V$ is constant on $[0, 1]$, which is equivalent to $V$ being constant.

## Depends on

- [Lifson–Jackson harmonic-mean formula for periodic diffusivity](lifson-jackson-harmonic-mean-diffusivity-formula.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Proof depends on

- [Lifson–Jackson harmonic-mean formula for periodic diffusivity](lifson-jackson-harmonic-mean-diffusivity-formula.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 13, Section 13.6.1, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- S. Lifson and J. L. Jackson, *On the Self-Diffusion of Ions in a Polyelectrolyte Solution*, J. Chem. Phys. 36 (1962), 2410–2414, [AIP](https://doi.org/10.1063/1.1732899).
