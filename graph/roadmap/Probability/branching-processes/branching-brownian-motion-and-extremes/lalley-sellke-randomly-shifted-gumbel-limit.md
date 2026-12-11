# Lalley–Sellke derivative martingale convergence and randomly shifted Gumbel limit

The critical derivative martingale $Z(t)$ of branching Brownian motion converges almost surely to a strictly positive limit $Z_{\infty}$, and the limiting distribution of $M_t - m(t)$ is a Gumbel law randomly shifted by $\frac{1}{\sqrt{2}} \ln(C Z_{\infty})$.

Let $M_t$ be the maximum of standard 1D binary branching Brownian motion, let $m(t) = \sqrt{2}\,t - \frac{3}{2\sqrt{2}}\ln t$, and let $Z(t)$ be the critical derivative martingale.

**Almost-sure convergence of the derivative martingale.** As $t \to \infty$, $Z(t)$ converges almost surely to a strictly positive, finite random variable $Z_{\infty} \in (0, \infty)$ with $\mathbb{E}[Z_{\infty}] = +\infty$ (whereas the critical additive martingale $W_{\sqrt{2}}(t) \to 0$ almost surely).

**Conditional and unconditional randomly shifted Gumbel limit.** There exists a universal constant $C > 0$ such that for every $x \in \mathbb{R}$, almost surely,

$$
\lim_{s \to \infty} \lim_{t \to \infty} \mathbb{P}\bigl(M_{t + s} - m(t + s) \le x \mid \mathcal{F}_s\bigr) = \exp\!\left(-C Z_{\infty} e^{-\sqrt{2}\,x}\right),
$$

and unconditionally,

$$
\lim_{t \to \infty} \mathbb{P}\bigl(M_t - m(t) \le x\bigr) = 1 - w_{\sqrt{2}}(x + C_0) = \mathbb{E}\!\left[\exp\!\left(-C Z_{\infty} e^{-\sqrt{2}\,x}\right)\right].
$$

Thus the critical FKPP traveling wave is a location mixture of Gumbel distributions shifted by $\frac{1}{\sqrt{2}} \ln(C Z_{\infty})$.

## Depends on

- [Bramson's logarithmic shift for the maximum of branching Brownian motion](bramson-logarithmic-shift-of-bbm-maximum.md)
- [Additive and derivative martingales of branching Brownian motion](additive-and-derivative-martingales-of-bbm.md)

## Proof depends on

- [Bramson's logarithmic shift for the maximum of branching Brownian motion](bramson-logarithmic-shift-of-bbm-maximum.md)
- [Additive and derivative martingales of branching Brownian motion](additive-and-derivative-martingales-of-bbm.md)
- [Martingale almost-sure convergence theorem](../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)
- [The size-biased Galton–Watson tree and its spine](../galton-watson-process/size-biased-galton-watson-measure-and-spine-deco.md)

## Sources

- S. P. Lalley and T. Sellke, *A conditional limit theorem for the frontier of a branching Brownian motion*, Ann. Probab. 15(3) (1987), 1052–1061, [Project Euclid](https://doi.org/10.1214/aop/1176992080).
- A. Bovier, *Gaussian Processes on Trees*, Cambridge University Press (2017), [Cambridge University Press](https://doi.org/10.1017/9781316675779).
