# Airy kernel and the GUE Tracy–Widom distribution $F_2$

The Airy kernel $K_{\mathrm{Ai}}(x, y)$ is defined as the soft-edge determinantal correlation kernel, and its rightmost-particle distribution $F_2(s)$ is defined as the Fredholm determinant of $K_{\mathrm{Ai}}$ on $(s, \infty)$.

Let $\operatorname{Ai} : \mathbb{R} \to \mathbb{R}$ be the Airy function solving $\operatorname{Ai}''(x) = x \operatorname{Ai}(x)$ with rapid decay of order $x^{-1/4} e^{-2x^{3/2}/3}$ as $x \to +\infty$. The **Airy kernel** on $\mathbb{R}^2$ is defined by

$$
K_{\mathrm{Ai}}(x, y) := \begin{cases} \dfrac{\operatorname{Ai}(x)\operatorname{Ai}'(y) - \operatorname{Ai}'(x)\operatorname{Ai}(y)}{x - y} & \text{if } x \ne y, \\[6pt] (\operatorname{Ai}'(x))^2 - x(\operatorname{Ai}(x))^2 & \text{if } x = y, \end{cases}
$$

which defines a Hermitian orthogonal projection on $L^2(\mathbb{R})$ whose restriction to $(s, \infty)$ is trace-class for every $s \in \mathbb{R}$. The **GUE Tracy–Widom cumulative distribution function** $F_2 : \mathbb{R} \to (0, 1)$ is

$$
F_2(s) := \det\bigl(I - K_{\mathrm{Ai}} \mathbf{1}_{(s, \infty)}\bigr) = \exp\left(-\int_s^\infty (x - s)\, q(x)^2\, dx\right),
$$

where $q$ is the unique Hastings–McLeod solution to Painlevé II, $q''(s) = s q(s) + 2 q(s)^3$ with $q(s) \sim \operatorname{Ai}(s)$ as $s \to +\infty$.

## Depends on

- [Continuum determinantal point process](continuum-determinantal-point-process.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](fredholm-determinant-gap-probability.md)

## Proof depends on

- [Continuum determinantal point process](continuum-determinantal-point-process.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](fredholm-determinant-gap-probability.md)

## Sources

- C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys. 159 (1994), 151–174, [Project Euclid](https://projecteuclid.org/euclid.cmp/1104254495).
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 3, Section 3.1 and Section 3.8.
