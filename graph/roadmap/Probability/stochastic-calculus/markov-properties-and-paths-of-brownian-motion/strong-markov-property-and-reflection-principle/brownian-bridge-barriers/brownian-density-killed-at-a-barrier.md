# Brownian transition density killed at a barrier

Brownian motion started below a level $b$ and killed when it first reaches $b$ has an explicit density for the paths that survive: the free Gaussian density minus its mirror image through $b$. This is the method of images. The killed densities form a sub-Markov kernel that satisfies Chapman-Kolmogorov.

## Statement

Let $(W_s)_{s \ge 0}$ be a standard one-dimensional Brownian motion with continuous paths, and write $P_x$ for its law when $W_0 = x$. For $t > 0$ let

$$
\varphi_t(z) = \frac{1}{\sqrt{2\pi t}}\, e^{-z^2/(2t)}, \qquad z \in \mathbb{R},
$$

be the $N(0,t)$ density, and let $M_t = \max_{0 \le s \le t} W_s$ be the running maximum, which exists because the paths are continuous on the compact interval $[0,t]$.

**Theorem.** Fix a level $b \in \mathbb{R}$, a time $t > 0$ and a starting point $x < b$. Then for every Borel set $A \subseteq (-\infty, b)$,

$$
P_x\bigl(W_t \in A,\ M_t < b\bigr) = \int_A p^b_t(x,y)\, dy,
$$

where for $x, y < b$

$$
p^b_t(x,y) = \varphi_t(y - x) - \varphi_t(2b - x - y).
$$

Moreover:

1. **Positivity.** $p^b_t(x,y) > 0$ for all $x, y < b$.
2. **Boundary condition.** $p^b_t(x,y) \to 0$ as $y \uparrow b$ and as $x \uparrow b$.
3. **Sub-Markov mass.** For $x < b$,

$$
\int_{-\infty}^{b} p^b_t(x,y)\, dy = P_x(M_t < b) = 2\Phi\!\left(\frac{b - x}{\sqrt{t}}\right) - 1 < 1,
$$

where $\Phi$ is the standard normal distribution function.

4. **Chapman-Kolmogorov.** For $s, t > 0$ and $x, y < b$,

$$
\int_{-\infty}^{b} p^b_s(x,z)\, p^b_t(z,y)\, dz = p^b_{s+t}(x,y).
$$

The event $\{M_t < b\}$ may be replaced by $\{M_t \le b\}$ without changing any probability, since $P_x(M_t = b) = 0$ for $t > 0$. The starting point must satisfy $x < b$ strictly; for $x \ge b$ the event $\{M_t < b\}$ is empty.

## Proof

*Density.* Put $a = b - x > 0$. Under $P_x$, the process $W - x$ is a standard Brownian motion from $0$, and $\{M_t \ge b\}$ is the event that it reaches level $a$ by time $t$. The [Reflection principle](../reflection-principle.md), applied at the hitting time of $a$ and translated back by $x$, gives for every $c \le b$

$$
P_x\bigl(W_t \le c,\ M_t \ge b\bigr) = P_x\bigl(W_t \ge 2b - c\bigr).
$$

Hence for $c \le b$

$$
P_x\bigl(W_t \le c,\ M_t < b\bigr) = P_x(W_t \le c) - P_x(W_t \ge 2b - c) = \int_{-\infty}^{c} \varphi_t(y - x)\, dy - \int_{-\infty}^{c} \varphi_t(2b - y - x)\, dy,
$$

using the substitution $u = 2b - y$ in the second term. The sets $(-\infty, c]$ with $c < b$ form a $\pi$-system generating the Borel sets of $(-\infty, b)$, so the two finite measures $A \mapsto P_x(W_t \in A, M_t < b)$ and $A \mapsto \int_A p^b_t(x,y)\,dy$ agree on all Borel $A \subseteq (-\infty, b)$.

*Positivity.* For $x, y < b$,

$$
(2b - x - y)^2 - (y - x)^2 = 4(b - x)(b - y) > 0,
$$

so $|2b - x - y| > |y - x|$, and $\varphi_t$ is strictly decreasing in $|z|$. Therefore $\varphi_t(y - x) > \varphi_t(2b - x - y)$.

*Boundary condition.* At $y=b$ the two arguments coincide; at $x=b$ they are negatives of each other. The Gaussian density is even and continuous.

*Mass.* Integrating the density over $(-\infty, b)$ gives $\Phi\bigl((b - x)/\sqrt{t}\bigr) - \bigl(1 - \Phi\bigl((b - x)/\sqrt{t}\bigr)\bigr)$, which is strictly less than $1$ because $b - x < \infty$.

*Chapman-Kolmogorov.* Write $f(z) = p^b_s(x,z)$ and $g(z) = p^b_t(z,y)$, extended to all $z \in \mathbb{R}$ by the same formulas. Since $\varphi$ is even, $f(2b - z) = -f(z)$ and $g(2b - z) = -g(z)$, so $fg$ is invariant under the reflection $z \mapsto 2b - z$, and

$$
\int_{-\infty}^{b} f g\, dz = \frac{1}{2} \int_{\mathbb{R}} f g\, dz.
$$

Expanding $fg$ into four Gaussian products and using $\int_{\mathbb{R}} \varphi_s(z - u)\, \varphi_t(v - z)\, dz = \varphi_{s+t}(v - u)$, with the substitution $z \mapsto 2b - z$ in the terms containing $2b$, gives

$$
\int_{\mathbb{R}} f g\, dz = 2\bigl[\varphi_{s+t}(y - x) - \varphi_{s+t}(2b - x - y)\bigr] = 2\, p^b_{s+t}(x,y).
$$

Halving yields the claim.

## Remarks

- **Method of images.** For fixed $x < b$, the function $(t,y) \mapsto p^b_t(x,y)$ solves the heat equation $\partial_t p = \tfrac12 \partial_y^2 p$ on $t > 0$, $y < b$. It satisfies the absorbing boundary condition $p = 0$ at $y = b$ and converges to the point mass at $x$ as $t \downarrow 0$. The subtracted term is the free density of a source at the mirror point $2b - x$.
- A lower barrier $a$ with $x, y > a$ is handled by the symmetry $W \mapsto -W$: the density is $\varphi_t(y - x) - \varphi_t(x + y - 2a)$.

## Depends on

- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Reflection principle](../reflection-principle.md)

## Sources

- K. Siegrist, [Standard Brownian Motion](https://www.randomservices.org/random/brown/Standard.html), “The Reflection Principle” and “Maximums and Hitting Times”. The density is obtained by subtracting the reflected mass, and the semigroup calculation uses Gaussian convolution.
- I. Karatzas and S. E. Shreve, [*Brownian Motion and Stochastic Calculus*](https://doi.org/10.1007/978-1-4612-0949-2), second edition, §2.8.A, “Brownian motion and its running maximum” (pp. 95–96), and §2.8.B, “Brownian motion on a half-line” (p. 97).
