# Helffer–Sjöstrand functional calculus formula

Every compactly supported $C^2$ test function $f : \mathbb{R} \to \mathbb{R}$ admits an almost-analytic extension $\tilde{f}$ on $\mathbb{C}$ expressing $\int_{\mathbb{R}} f(x)\, d\nu(x)$ for any finite signed Borel measure $\nu$ in terms of its Stieltjes transform on $\mathbb{C}_+$.

Let $f \in C_c^2(\mathbb{R}, \mathbb{R})$ be twice continuously differentiable with compact support, and let $\chi \in C_c^\infty(\mathbb{R}, [0, 1])$ be an **even** smooth cutoff ($\chi(-y) = \chi(y)$ for all $y \in \mathbb{R}$) with $\chi(y) = 1$ for $|y| \le \eta_1$ and $\chi(y) = 0$ for $|y| \ge 2\eta_1$ (for some fixed $\eta_1 > 0$). Define the **almost-analytic extension** $\tilde{f} : \mathbb{C} \to \mathbb{C}$ by

$$
\tilde{f}(x + iy) := \bigl(f(x) + i y f'(x)\bigr) \chi(y), \qquad x, y \in \mathbb{R}.
$$

With the Wirtinger derivative $\partial_{\bar z} = \frac{1}{2}(\partial_x + i\partial_y)$, one has $\partial_{\bar z} \tilde{f}(x + iy) = \frac{i}{2} y f''(x) \chi(y) + \frac{i}{2}(f(x) + iy f'(x)) \chi'(y)$, which vanishes to order $O(|y|)$ as $y \to 0$. Then for every real $\lambda \in \mathbb{R}$,

$$
f(\lambda) = \frac{1}{\pi} \int_{\mathbb{R}^2} \frac{\partial_{\bar z} \tilde{f}(x + iy)}{\lambda - (x + iy)}\, dx\, dy = \frac{1}{2\pi} \int_{\mathbb{R}^2} \frac{i y f''(x) \chi(y) + i(f(x) + iy f'(x)) \chi'(y)}{\lambda - x - iy}\, dx\, dy,
$$

where the integral converges absolutely because $|\partial_{\bar z} \tilde{f}(x + iy)| \le C|y|$ near $y = 0$ and $|\lambda - x - iy|^{-1} \le |y|^{-1}$. Because $f$ is real-valued and $\chi$ is even, the integrand for $y < 0$ is the complex conjugate of that for $y > 0$; integrating against any finite signed Borel measure $\nu$ on $\mathbb{R}$ with Stieltjes transform $m_\nu(z) = \int_{\mathbb{R}} (\lambda - z)^{-1}\, d\nu(\lambda)$ yields

$$
\int_{\mathbb{R}} f(\lambda)\, d\nu(\lambda) = \frac{1}{\pi} \int_{\mathbb{R}} \int_0^\infty \operatorname{Re}\!\left[\bigl(i y f''(x)\chi(y) + i(f(x) + iy f'(x))\chi'(y)\bigr)\, m_\nu(x + iy)\right] dy\, dx.
$$

## Expansion

Statement prerequisites:

- [Stieltjes transform of a probability measure](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

Proof prerequisites:

- [Stieltjes transform of a probability measure](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Sources

- E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge Studies in Advanced Mathematics 42, Cambridge University Press (1995), [Cambridge University Press](https://doi.org/10.1017/CBO9780511623721), Chapter 2, Section 2.2, Lemma 2.2.1.
- B. Helffer and J. Sjöstrand, *Équation de Schrödinger avec champ magnétique et équation de Harper*, in *Schrödinger Operators* (Sønderborg, 1988), Lecture Notes in Physics 345, Springer (1989), 118–197, [Springer](https://doi.org/10.1007/3-540-51783-9_19).
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
