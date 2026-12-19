# Gaussian white-noise experiment with a variance function

For an integer $n \ge 1$, a known function $\lambda$ and a set $\Theta$ of mean functions on $[0, 1]$, the white-noise experiment observes the whole path of the process $Z^{(n)}$ with $dZ^{(n)}_t = \mu(t)\,dt + \lambda(t)\,dB_t/\sqrt{n}$, for an unknown $\mu \in \Theta$, where $B$ is a standard Brownian motion.

Let $n \ge 1$ be an integer, let $\lambda : [0, 1] \to (0, \infty)$ be a measurable function with $\int_0^1 \lambda(t)^2\,dt < \infty$, and let $\Theta$ be a nonempty set of Lebesgue-integrable functions $\mu : [0, 1] \to \mathbb{R}$, the *mean functions*. Let $(B_t)_{t \in [0, 1]}$ be a standard Brownian motion with $B_0 = 0$. For $\mu \in \Theta$, let $Z^{(n)} = (Z^{(n)}_t)_{t \in [0, 1]}$ be the process

$$
Z^{(n)}_t = \int_0^t \mu(s)\,ds + \frac{1}{\sqrt{n}} \int_0^t \lambda(s)\,dB_s, \qquad t \in [0, 1],
$$

where $\int_0^t \lambda(s)\,dB_s$ is the Itô integral of the deterministic integrand $\lambda$, taken in a version with continuous paths; in differential notation, $dZ^{(n)}_t = \mu(t)\,dt + \lambda(t)\,dB_t/\sqrt{n}$, and $\lambda(t)^2/n$ is the *variance function*. Let $Q_{n,\mu}$ be the law of $Z^{(n)}$ on the space $C([0, 1])$ of continuous functions on $[0, 1]$ with the Borel σ-algebra of the uniform topology. The *white-noise experiment* is

$$
\mathcal{W}_n = \bigl(C([0, 1]), \mathcal{B}(C([0, 1])), \{Q_{n,\mu} : \mu \in \Theta\}\bigr),
$$

and $(\mathcal{W}_n)_{n \ge 1}$ is a sequence of experiments with the common parameter set $\Theta$.

The page assumes that the time interval is $[0, 1]$, that $\lambda$ is measurable with $\int_0^1 \lambda^2 < \infty$, and that every mean function is integrable.

## Depends on

- [Statistical experiment and dominated experiment](../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/statistical-experiment.md)
- [Standard real Brownian motion](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md)
- [Itô integral process](../../../stochastic-calculus/it-integral/ito-integral-2.md)
- [Continuous modification of the Itô integral](../../../stochastic-calculus/it-integral/ito-integral-continuous-modification.md)

## Proof depends on

None.

## Sources

- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, Section 2, p. 2386, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).
