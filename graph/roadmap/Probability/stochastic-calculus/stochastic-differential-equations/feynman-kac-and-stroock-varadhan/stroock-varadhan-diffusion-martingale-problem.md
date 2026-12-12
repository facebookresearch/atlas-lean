# Stroock–Varadhan martingale problem for multidimensional diffusions

The Stroock–Varadhan martingale problem for measurable coefficients $(b, a)$ on $\mathbb{R}^d$ asks for a probability measure $\mathbb{P}$ on canonical continuous path space $C([0, \infty), \mathbb{R}^d)$ making $f(X_t) - f(X_0) - \int_0^t L_s f(X_s)\,ds$ a martingale for all $f \in C_c^2(\mathbb{R}^d)$.

Fix $d \ge 1$, let $W_d = C([0, \infty), \mathbb{R}^d)$ carry its canonical coordinate process $X_t(\omega) = \omega(t)$ and natural filtration $\mathcal{B}_t = \sigma(X_s : 0 \le s \le t)$. Let $b : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^d$ and $a : [0, \infty) \times \mathbb{R}^d \to \mathcal{S}_+^d$ (symmetric positive-semidefinite $d \times d$ matrices) be Borel measurable and locally bounded, and define the second-order differential generator

$$
(L_t f)(x) = \sum_{i=1}^d b_i(t, x)\, \partial_i f(x) + \frac{1}{2}\sum_{i,j=1}^d a_{ij}(t, x)\, \partial_{ij} f(x), \qquad f \in C_c^2(\mathbb{R}^d).
$$

A probability measure $\mathbb{P}$ on $(W_d, \mathcal{B}_\infty)$ **solves the Stroock–Varadhan martingale problem** for $(b, a)$ starting at $(s, x) \in [0, \infty) \times \mathbb{R}^d$ if $\mathbb{P}(X_t = x \text{ for all } 0 \le t \le s) = 1$ and for every $f \in C_c^2(\mathbb{R}^d)$, the process

$$
M_t^f := f(X_t) - f(X_s) - \int_s^t (L_r f)(X_r)\, dr, \qquad t \ge s,
$$

is a $(\mathcal{B}_t)_{t \ge s}$-martingale under $\mathbb{P}$. The martingale problem is **well-posed** if a unique solution $\mathbb{P}_{s,x}$ exists for every $(s, x)$.

## Depends on

- [Martingale problems](../../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Proof depends on

- [Martingale problems](../../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Sources

- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Classics in Mathematics, Springer (2006), [Springer](https://link.springer.com/book/10.1007/3-540-28999-2), Chapter 6, Section 6.0 and Definition 6.1.1.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 5, Section 5.4, Definition 5.4.15.
