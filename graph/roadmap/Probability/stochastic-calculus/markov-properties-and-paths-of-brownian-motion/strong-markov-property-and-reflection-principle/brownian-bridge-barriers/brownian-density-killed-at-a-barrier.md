# Brownian transition density killed at a barrier

Brownian motion started below a level $b$ and killed when it first reaches $b$ has an explicit density for the paths that survive: the free Gaussian density minus its mirror image through $b$. This is the method of images. The killed densities form a sub-Markov kernel that satisfies Chapman-Kolmogorov.

## Statement

Let $(B_s)_{s \ge 0}$ be a standard one-dimensional Brownian motion started at $0$ with every path continuous, and for $x \in \mathbb{R}$ write $W_s = x + B_s$ for the process started at $x$. For $t > 0$ let

$$
\varphi_t(z) = \frac{1}{\sqrt{2\pi t}}\, e^{-z^2/(2t)}, \qquad z \in \mathbb{R},
$$

be the $N(0,t)$ density, and let $M_t = \max_{0 \le s \le t} W_s$ be the running maximum, which exists because the paths are continuous on the compact interval $[0,t]$. Fix a level $b \in \mathbb{R}$, and for $t > 0$ and $x, y \in \mathbb{R}$ let

$$
p^b_t(x,y) = \varphi_t(y - x) - \varphi_t(2b - x - y).
$$

**Theorem.** For all $s, t > 0$:

1. **Density.** For $x < b$ and every Borel set $A \subseteq (-\infty, b)$,

$$
P\bigl(W_t \in A,\ M_t < b\bigr) = \int_A p^b_t(x,y)\, dy.
$$

2. **Positivity.** $p^b_t(x,y) > 0$ for all $x, y < b$.
3. **Continuity and boundary values.** The map $(x,y) \mapsto p^b_t(x,y)$ is continuous on $\mathbb{R} \times \mathbb{R}$, $p^b_t(x,b) = 0$ for every $x \in \mathbb{R}$, $p^b_t(b,y) = 0$ for every $y \in \mathbb{R}$, and $p^b_t(x,y) \to 0$ as $(x,y) \to (b,b)$.
4. **Sub-Markov mass.** For $x < b$, the function $y \mapsto p^b_t(x,y)$ is integrable on $(-\infty, b)$ and

$$
P(M_t < b) = \int_{-\infty}^{b} p^b_t(x,y)\, dy = 2\Phi\!\left(\frac{b - x}{\sqrt{t}}\right) - 1 < 1,
$$

where $\Phi$ is the standard normal distribution function.

5. **Chapman-Kolmogorov.** For $x, y < b$, the function $z \mapsto p^b_s(x,z)\, p^b_t(z,y)$ is integrable on $(-\infty, b)$ and

$$
\int_{-\infty}^{b} p^b_s(x,z)\, p^b_t(z,y)\, dz = p^b_{s+t}(x,y).
$$

6. **Kernel.** There are kernels $(K_r)_{r \ge 0}$ from $(-\infty, b)$ to itself such that for each $x < b$ the measure $K_t(x)$, viewed on $\mathbb{R}$, has density $y \mapsto p^b_t(x,y)$ with respect to Lebesgue measure on $(-\infty, b)$; $K_t(x)$ has total mass at most $1$; and $K_{s+t} = K_t \circ K_s$.

## Expansion

Statement prerequisites:

- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

Proof prerequisites:

- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Reflection principle](../reflection-principle.md)

## Sources

- K. Siegrist, [Standard Brownian Motion](https://www.randomservices.org/random/brown/Standard.html), “The Reflection Principle” (path reflection after the first hit) and “Maximums and Hitting Times” (maximum law).
- I. Karatzas and S. E. Shreve, [*Brownian Motion and Stochastic Calculus*](https://doi.org/10.1007/978-1-4612-0949-2), second edition, §2.8.A, “Brownian motion and its running maximum” (pp. 95–96), and §2.8.B, “Brownian motion on a half-line” (p. 97).
