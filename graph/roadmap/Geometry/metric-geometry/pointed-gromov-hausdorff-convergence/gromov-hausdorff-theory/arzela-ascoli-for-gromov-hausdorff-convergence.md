# Generalized Arzelà–Ascoli theorem for Gromov–Hausdorff convergence

Given sequences of compact metric spaces $X_n \to X$ and $Y_n \to Y$ converging in the Gromov–Hausdorff distance and uniformly equicontinuous maps $f_n : X_n \to Y_n$ (for instance $L$-Lipschitz maps), a subsequence converges along the approximating correspondences to a continuous limit map $f : X \to Y$ with the same modulus of continuity.

Let $(X_n, d_{X_n}) \to (X, d_X)$ and $(Y_n, d_{Y_n}) \to (Y, d_Y)$ be sequences of nonempty compact metric spaces converging in the Gromov–Hausdorff distance, realized by isometric embeddings into common compact ambient spaces (or sequences of $\varepsilon_n$-isometries $\phi_n : X_n \to X$ and $\psi_n : Y_n \to Y$ with $\varepsilon_n \to 0$).

Let $f_n : X_n \to Y_n$ be maps satisfying a uniform modulus of continuity: there exists a continuous nondecreasing function $\omega : [0, \infty) \to [0, \infty)$ with $\omega(0) = 0$ (for example $\omega(r) = L r$ for $L$-Lipschitz maps) such that

$$d_{Y_n}(f_n(x), f_n(x')) \le \omega(d_{X_n}(x, x')) \qquad (n \ge 1,\; x, x' \in X_n).$$

Then there exist a subsequence $(n_k)$ and a continuous map $f : X \to Y$ with the same modulus $\omega$ such that $f_{n_k}$ converges uniformly to $f$ relative to the chosen approximations:

$$\sup_{x \in X_{n_k}} d_Y(\psi_{n_k}(f_{n_k}(x)), f(\phi_{n_k}(x))) \to 0 \qquad (k \to \infty).$$

## Depends on

- [Pointed Gromov–Hausdorff convergence](../pointed-ghconverges.md)
- [Gromov's pointed precompactness theorem](gromov-pointed-precompactness-theorem.md)

## Proof depends on

- [Pointed Gromov–Hausdorff convergence](../pointed-ghconverges.md)

## Sources

- D. Burago, Yu. Burago, and S. Ivanov, [*A Course in Metric Geometry*](https://doi.org/10.1090/gsm/033), AMS GSM 33, 2001, Ch. 7, §7.4, Proposition 7.4.12 and Exercise 7.5.14.
- M. Gromov, [*Metric Structures for Riemannian and Non-Riemannian Spaces*](https://doi.org/10.1007/978-0-8176-4583-0), Birkhäuser, 1999, Ch. 3.
