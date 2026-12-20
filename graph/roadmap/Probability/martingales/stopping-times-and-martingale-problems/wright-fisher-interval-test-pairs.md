# Bounded continuous tests for the two-allele Wright–Fisher generators

Let $\alpha\in\mathbb R$, let $\theta_1,\theta_2\ge 0$, and let $f:\mathbb R\to\mathbb R$ be twice continuously differentiable. On $I=[0,1]$ take the Wright–Fisher generator with genic selection and two-way mutation:

$$L_{\alpha,\theta}f(x)=\tfrac12 x(1-x)f''(x)+\left(\alpha x(1-x)+\tfrac12[\theta_1(1-x)-\theta_2 x]\right)f'(x).$$

Both $f|_I$ and $(L_{\alpha,\theta}f)|_I$ are bounded and continuous. This includes the selection-only generator $L_\alpha$ by setting $\theta_1=\theta_2=0$. The coefficients are polynomials and $f'$ and $f''$ are continuous on all of $I$, including its endpoints. The absolute values of both functions therefore attain finite maxima on $I$; no bound on $f$ outside $I$ is needed.

## Depends on

- [Two-allele generator with selection and mutation](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md)
- [Selection-only generator](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion/generator.md)

## Proof depends on

- [Zero mutation gives the selection-only generator](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator-zero-zero.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), [Chapter 10, §§1–2](https://doi.org/10.1002/9780470316658), on the Wright–Fisher diffusion and its two-allele specialization. The linked generators fix the normalization; the extreme value theorem supplies the bound.
