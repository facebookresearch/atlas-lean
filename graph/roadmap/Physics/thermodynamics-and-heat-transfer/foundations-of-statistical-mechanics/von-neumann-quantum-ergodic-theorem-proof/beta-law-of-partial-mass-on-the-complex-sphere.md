# Beta law of the partial mass of a uniform point on the complex sphere

For a uniformly distributed point on the unit sphere of $\mathbb C^S$, the total squared modulus of its first $s$ coordinates follows the beta law with parameters $s$ and $S - s$.

Let $1 \le s < S$ be integers and let $x = (x_1, \dots, x_S)$ be distributed according to the uniform probability measure on the unit sphere $\sum_{\rho = 1}^{S} |x_\rho|^2 = 1$ of $\mathbb C^S$, that is, the [uniform law on the unit sphere](../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md) of $\mathbb R^{2S}$ under the identification of $\mathbb C^S$ with $\mathbb R^{2S}$ by real and imaginary parts. Then $Y = \sum_{\rho = 1}^{s} |x_\rho|^2$ has the density

$$
W(u) = \frac{(S - 1)!}{(s - 1)!\,(S - s - 1)!}\, u^{s - 1} (1 - u)^{S - s - 1}, \qquad 0 \le u \le 1,
$$

and for every integer $m \ge 0$

$$
\mathbb E\big[Y^m\big] = \frac{s (s + 1) \cdots (s + m - 1)}{S (S + 1) \cdots (S + m - 1)} .
$$

## Depends on

- [Sphere law](../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md)

## Proof depends on

None.

## Sources

- J. von Neumann, "Proof of the ergodic theorem and the H-theorem in quantum mechanics", translated by R. Tumulka, *The European Physical Journal H* 35 (2010), 201–237; arXiv:1003.2133v2, Appendix A.2, Eqs. (129)–(141) (the translation's numbering): the density of the partial mass on the real sphere, its complex version obtained by doubling the dimensions, the normalizing factor, and the moments. [doi:10.1140/epjh/e2010-00008-5](https://doi.org/10.1140/epjh/e2010-00008-5)
- J. von Neumann, "Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik", *Zeitschrift für Physik* 57 (1929), 30–70. [doi:10.1007/BF01339852](https://doi.org/10.1007/BF01339852)
