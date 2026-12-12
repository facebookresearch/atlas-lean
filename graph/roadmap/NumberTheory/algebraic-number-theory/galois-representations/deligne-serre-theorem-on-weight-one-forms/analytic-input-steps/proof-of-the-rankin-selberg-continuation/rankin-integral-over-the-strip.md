# Rankin's integral over the strip

Let $k$ be an integer, and let $f = \sum_{n \ge 1} a_n q^n$ and $g = \sum_{n \ge 1} b_n q^n$, $q = e^{2\pi i z}$, be given by
expansions converging absolutely on the upper half-plane; the absolute convergence is a hypothesis here. Write $z = x + iy$, and
let the strip be $0 < x \le 1$, $y > 0$. For real $\sigma$ with $\sigma + k - 1 > 0$,

$$\int_0^\infty \int_0^1 |f(z)|^2\, y^{\sigma + k}\, \frac{dx\, dy}{y^2} = (4\pi)^{-(\sigma + k - 1)}\, \Gamma(\sigma + k - 1) \sum_{n \ge 1} |a_n|^2\, n^{-(\sigma + k - 1)},$$

both sides in $[0, \infty]$. If, for some $s \in \mathbb{C}$ with $\sigma = \operatorname{Re}(s) > 1 - k$, the integrals of
$|f|^2 y^{\sigma + k - 2}$ and $|g|^2 y^{\sigma + k - 2}$ over the strip are finite, then $\sum_n a_n \overline{b_n}\, n^{-(s + k - 1)}$
converges absolutely and

$$\int_0^\infty \int_0^1 f(z)\, \overline{g(z)}\, y^{s + k}\, \frac{dx\, dy}{y^2} = (4\pi)^{-(s + k - 1)}\, \Gamma(s + k - 1) \sum_{n \ge 1} a_n \overline{b_n}\, n^{-(s + k - 1)}.$$

## Sources

- H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture 21 (notes by B. Mirza):
  formulas (3) and (4), the integral over $0 \le x \le 1$ of the product of the two expansions, "the innermost parentheses is
  equal to the Kronecker delta function", and the change of variable $u = 4\pi n y$, for level one.
