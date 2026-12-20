# Geometric ergodicity criteria for random-walk Metropolis

A symmetric random-walk Metropolis–Hastings chain on $\mathbb{R}^d$ is geometrically ergodic under log-concave tails in $d = 1$ or super-exponential tails with regular contours in $d \ge 2$, while finite exponential moments of $\pi$ are necessary for geometric ergodicity.

Let $\pi$ be a strictly positive, continuously differentiable probability density on $\mathbb{R}^d$ ($d \ge 1$) with respect to Lebesgue measure, and let $P$ be the symmetric random-walk Metropolis–Hastings kernel with proposal density $q(x, y) = q_0(y - x)$, where $q_0$ is symmetric and bounded away from zero on an open neighborhood of $0$.

1. (Sufficiency in $d = 1$, Mengersen–Tweedie) Suppose $d = 1$, $\int_{\mathbb{R}} e^{s|z|} q_0(z)\,dz < \infty$ for some $s > 0$, and $\pi$ is **log-concave in the tails**: there exist $\alpha > 0$ and $x_1 \ge 0$ such that $\log \pi(x) - \log \pi(y) \ge \alpha(y - x)$ for all $y \ge x \ge x_1$ and $\log \pi(x) - \log \pi(y) \ge \alpha(x - y)$ for all $y \le x \le -x_1$. Then $P$ is geometrically ergodic (with Lyapunov function $V(x) = e^{s'|x|}$ for $0 < s' < \min(s, \alpha)$).
2. (Sufficiency in $d \ge 2$, Jarner–Hansen) If $d \ge 2$ and $\pi$ is **super-exponential** in the tails with regular contours, meaning

$$
\lim_{\|x\| \to \infty} \frac{x}{\|x\|} \cdot \nabla \log \pi(x) = -\infty \qquad \text{and} \qquad \limsup_{\|x\| \to \infty} \frac{x}{\|x\|} \cdot \frac{\nabla \pi(x)}{\|\nabla \pi(x)\|} < 0
$$

(with $\nabla \pi(x) \ne 0$ for sufficiently large $\|x\|$), then $P$ is geometrically ergodic with Lyapunov function $V(x) = c \, \pi(x)^{-1/2}$ ($c > 0$).
3. (Necessity of exponential moments, Jarner–Tweedie) For any $d \ge 1$, because every random-walk Metropolis increment is stochastically dominated by the proposal $q_0$ (so the Jarner–Tweedie increment-tightness hypothesis holds automatically whenever $q_0$ is a probability density), geometric ergodicity of $P$ requires $\int_{\mathbb{R}^d} e^{s \|x\|} \pi(x) \, dx < \infty$ for some $s > 0$; in particular, polynomial and sub-exponential targets are never geometrically ergodic.

## Proof sketch

For sufficiency, compact balls $\{x : \|x\| \le R\}$ are small sets because $q_0$ is bounded below near $0$ and $\pi$ is continuous and strictly positive. Evaluating $PV(x)/V(x)$ for $V(x) = e^{s'|x|}$ ($d = 1$, $0 < s' < \min(s, \alpha)$) or $V(x) = c \pi(x)^{-1/2}$ ($d \ge 2$) by splitting into acceptance and rejection regions shows $\limsup_{\|x\|\to\infty} PV(x)/V(x) < 1$. For necessity, Jarner–Tweedie show that every geometric drift function for a random-walk chain must grow at least exponentially in $\|x\|$, forcing $\pi(e^{s\|\cdot\|}) < \infty$.

## Depends on

- [Metropolis–Hastings transition with densities](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-transition.md)
- [Geometric Foster–Lyapunov drift condition](foster-lyapunov-geometric-drift-condition.md)
- [Meyn–Tweedie geometric ergodicity theorem](meyn-tweedie-geometric-ergodicity.md)

## Proof depends on

- [Reversibility of the Metropolis–Hastings transition with densities](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)
- [Reversibility of a Markov kernel implies invariance](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/metropolis-hastings-with-densities/reversible-kernel-invariance.md)
- [Small sets and minorization conditions](small-sets-and-minorization-condition.md)
- [Geometric Foster–Lyapunov drift condition](foster-lyapunov-geometric-drift-condition.md)
- [Meyn–Tweedie geometric ergodicity theorem](meyn-tweedie-geometric-ergodicity.md)

## Sources

- K. L. Mengersen and R. L. Tweedie, *Rates of convergence of the Hastings and Metropolis algorithms*, Annals of Statistics 24(1) (1996), 101–121, Theorem 3.2, [DOI:10.1214/aos/1033066201](https://doi.org/10.1214/aos/1033066201).
- S. F. Jarner and E. Hansen, *Geometric ergodicity of Metropolis algorithms*, Stochastic Processes and their Applications 85(2) (2000), 341–361, Theorem 4.3, [DOI:10.1016/S0304-4149(99)00082-4](https://doi.org/10.1016/S0304-4149(99)00082-4).
- S. F. Jarner and R. L. Tweedie, *Necessary conditions for geometric and polynomial ergodicity of random-walk-type Markov chains*, Bernoulli 9(4) (2003), 559–578, Theorem 2.2, [DOI:10.3150/bj/1066223270](https://doi.org/10.3150/bj/1066223270).
