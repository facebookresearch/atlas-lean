# Marchenko–Pastur distribution and its Stieltjes transform

For a real aspect ratio $c > 0$, set $\lambda_- = (1 - \sqrt{c})^2$ and $\lambda_+ = (1 + \sqrt{c})^2$. The **Marchenko–Pastur distribution** $\mu_c$ is a probability measure on $\mathbb R$ supported on $[0,\infty)$. It has an atom at zero precisely when $c > 1$:

$$
\mu_c(dx) = \max\left(1 - \frac{1}{c}, 0\right) \delta_0(dx) + f_c(x)\,dx.
$$

Here $\delta_0$ is the unit point mass at zero and the density is

$$
f_c(x) = \begin{cases}
\dfrac{\sqrt{(\lambda_+ - x)(x - \lambda_-)}}{2\pi c x} & \lambda_- \le x \le \lambda_+,\ x > 0, \\
0 & \text{otherwise}.
\end{cases}
$$

The density $f_c$ is Lebesgue integrable even when $c = 1$, where $\lambda_- = 0$ and $f_c$ has an inverse-square-root singularity as $x$ tends to zero from the right.

The mass at zero is $\mu_c(\{0\}) = \max(1 - 1/c, 0)$. The support is compact and equals $[\lambda_-, \lambda_+]$ for $0 < c \le 1$ and $\{0\} \cup [\lambda_-, \lambda_+]$ for $c > 1$.

For every $z \in \mathbb C$ with $\operatorname{Im} z > 0$, the [Stieltjes transform](stieltjes-transform-and-inversion.md) is

$$
m_c(z) = \int_{\mathbb R} \frac{1}{x-z}\,d\mu_c(x)
= \frac{1-c-z+\sqrt{z-\lambda_-}\,\sqrt{z-\lambda_+}}{2cz},
$$

where each square root is taken separately on the principal branch. For every $w \in \mathbb C$,

$$
w = m_c(z) \quad\Longleftrightarrow\quad
\operatorname{Im} w > 0 \quad\text{and}\quad cz w^2 + (z+c-1)w + 1 = 0.
$$

## Sources

- Z. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed., Springer Series in Statistics, Springer (2010), [Springer](https://link.springer.com/book/10.1007/978-1-4419-0661-8), Chapter 3, Section 3.1, Equation (3.1.1) and Lemma 3.11.
- V. A. Marchenko and L. A. Pastur, *Distribution of eigenvalues for some sets of random matrices*, Mat. Sb. (N.S.) 72 (1967), 507–536, [Math. USSR Sb. translation](https://doi.org/10.1070/SM1967v001n04ABEH001994).
