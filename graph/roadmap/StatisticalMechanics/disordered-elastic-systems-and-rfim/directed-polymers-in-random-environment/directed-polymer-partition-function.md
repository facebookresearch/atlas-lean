# Directed polymer partition function and Gibbs measure

A lattice directed polymer in a random environment (DPRE) reweights paths of a $d$-dimensional simple symmetric random walk by the exponential of an i.i.d. space-time random potential $\beta \sum_{i=1}^n \omega(i, S_i)$.

Let $d \ge 1$ be an integer, and let $(S_n)_{n \ge 0}$ be the simple symmetric nearest-neighbor random walk on $\mathbb{Z}^d$ started at $S_0 = 0$, with path law $P_0$ and expectation $E_0$. Let $\omega = (\omega(i, x))_{i \ge 1,\, x \in \mathbb{Z}^d}$ be an i.i.d. family of real-valued random variables defined on a separate probability space $(\Omega, \mathcal{F}, \mathbb{P})$ with finite logarithmic moment generating function

$$
\lambda(\beta) := \log \mathbb{E}\bigl[e^{\beta \omega(1, 0)}\bigr] < \infty \qquad \text{for all } \beta \in \mathbb{R},
$$

and assume $\omega(1, 0)$ is non-degenerate ($\operatorname{Var}(\omega(1, 0)) > 0$).

**Definition.** For every horizon $n \ge 1$, inverse temperature $\beta \ge 0$, and environment realization $\omega \in \Omega$:

1. The *point-to-line polymer partition function* and *normalized partition function* are

$$
Z_n(\beta) := E_0\biggl[\exp\biggl(\beta \sum_{i=1}^{n} \omega(i, S_i)\biggr)\biggr],
\qquad
W_n(\beta) := \frac{Z_n(\beta)}{\mathbb{E}[Z_n(\beta)]} = E_0\biggl[\exp\biggl(\sum_{i=1}^{n} \bigl(\beta \omega(i, S_i) - \lambda(\beta)\bigr)\biggr)\biggr],
$$

with $Z_0(\beta) = W_0(\beta) = 1$. Because every Boltzmann factor $\exp(\beta \omega(i, S_i))$ is strictly positive, both $Z_n(\beta)$ and $W_n(\beta)$ are strictly positive for every $\omega$ and $n \ge 0$, with $\mathbb{E}[Z_n(\beta)] = e^{n \lambda(\beta)}$ and $\mathbb{E}[W_n(\beta)] = 1$.

2. The *quenched polymer Gibbs measure* $\mu_{n, \beta}^{\omega}$ on $n$-step nearest-neighbor paths $s = (s_0, s_1, \dots, s_n)$ with $s_0 = 0$ is

$$
\mu_{n, \beta}^{\omega}(S = s) := \frac{1}{Z_n(\beta)} \exp\biggl(\beta \sum_{i=1}^{n} \omega(i, s_i)\biggr)\, P_0(S = s).
$$

3. The *point-to-point partition function* to endpoint $x \in \mathbb{Z}^d$ is $Z_n(\beta; x) := E_0\bigl[\exp(\beta \sum_{i=1}^n \omega(i, S_i))\, \mathbf{1}\{S_n = x\}\bigr]$.

Notice that $S = (i, S_i)_{i=0}^n$ is the $1+d$-dimensional directed elastic line: the discrete random-walk weight plays the role of the elastic energy of the line while $\omega(i, x)$ is a site-uncorrelated random-bond potential.

## Depends on

None.

## Proof depends on

None.

## Background

- [Disordered elastic manifold Hamiltonian](../elastic-interfaces-and-imry-ma/disordered-elastic-manifold-hamiltonian.md): directed polymers as the $1+d$-dimensional elastic line model
- [Infinite-volume canonical free-energy function and Gibbs law](../../ensembles-and-thermodynamic-limit/ensembles-and-equivalence/canonical-free-energy-and-gibbs-measure.md): canonical Boltzmann reweighting and partition functions

## Sources

- F. Comets, *Directed Polymers in Random Environments*, Lecture Notes in Mathematics 2175, Springer, 2017, Chapter 1, §1.1–1.2, [doi:10.1007/978-3-319-50487-2](https://doi.org/10.1007/978-3-319-50487-2).
- F. Comets, T. Shiga, and N. Yoshida, "Directed polymers in a random environment: path localization and strong disorder", *Bernoulli* 9 (2003), 705–723, §1, [doi:10.3150/bj/1066223275](https://doi.org/10.3150/bj/1066223275).
