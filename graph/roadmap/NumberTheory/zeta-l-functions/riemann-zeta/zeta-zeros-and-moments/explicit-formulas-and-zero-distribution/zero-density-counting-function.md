# Zero-density counting function $N(\sigma, T)$

For $\sigma \in [\tfrac{1}{2}, 1]$ and $T > 0$, the zero-density function $N(\sigma, T)$ counts the nontrivial zeros of the Riemann zeta function with $\operatorname{Re}(\rho) \ge \sigma$ and $0 < \operatorname{Im}(\rho) \le T$, weighted by multiplicity.

Let $\sigma$ and $T$ be real numbers with $\tfrac{1}{2} \le \sigma \le 1$ and $T > 0$. Define

$$
N(\sigma, T) := \sum_{\substack{\rho = \beta + i\gamma \\ \zeta(\rho) = 0,\; \beta \ge \sigma,\; 0 < \gamma \le T}} m_\rho,
$$

where the sum ranges over distinct zeros $\rho$ of $\zeta(s)$ in the open critical strip $0 < \operatorname{Re}(s) < 1$ satisfying $\operatorname{Re}(\rho) \ge \sigma$ and $0 < \operatorname{Im}(\rho) \le T$, and $m_\rho \ge 1$ is the order of vanishing of $\zeta$ at $\rho$. Because $\zeta$ has no zeros on $\operatorname{Re}(s) \ge 1$, the condition $\beta \ge \sigma$ is equivalent to $\sigma \le \beta < 1$, and $N(1, T) = 0$.

## Depends on

- [The open critical strip](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/open-critical-strip.md)
- [Zero count with multiplicity](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/count-with-multiplicity.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)

## Proof depends on

None.

## Sources

- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Section 9.15, p. 231.
- H. Iwaniec and E. Kowalski, [*Analytic Number Theory*](https://doi.org/10.1090/coll/053), AMS Colloquium Publications 53 (2004), Section 10.2, p. 256.
- R. C. Vaughan, [*Math 597-05 Chapter 28: Zero Density Estimates*](https://personal.science.psu.edu/rcv4/597-5f25/Class597-28.pdf) (October 19, 2025), equation (28.1) (counting $|\operatorname{Im}\rho| \le T$, which equals $2 N(\sigma, T)$ by conjugate symmetry).
