# Laplacian-regularized manifold denoising and semi-supervised estimator

Graph-Laplacian regularization estimates a smooth signal on a point cloud from noisy or partially labelled observations by minimizing empirical squared loss penalized by a quadratic form in the $s$-th power of a symmetric positive semidefinite geometric graph Laplacian.

Let $X_1, \dots, X_n \in M \subset \mathbb{R}^D$ be sample points carrying a connected [geometric kernel graph](geometric-epsilon-and-gaussian-kernel-graphs.md) with symmetric positive semidefinite [geometric graph Laplacian](geometric-graph-laplacians.md) $L \in \{L_{n, \varepsilon}^{\mathrm{un}},\; L_{n, \varepsilon}^{\mathrm{sym}}\}$. Let $\Gamma \subseteq \{1, \dots, n\}$ be a nonempty labelled index set of size $n_{\mathrm{lab}} = |\Gamma| \ge 1$ with noisy observations $y_i = f^*(X_i) + \xi_i$ for $i \in \Gamma$ (the full-observation denoising case is $\Gamma = \{1, \dots, n\}$). Fix a regularization weight $\tau > 0$ and smoothness order $s \in \mathbb{N}_{\ge 1}$.

The *order-$s$ Laplacian-regularized least-squares estimator* $\hat{f}_{\tau, s} \in \mathbb{R}^n$ is the minimizer of the strictly convex quadratic objective

$$\hat{f}_{\tau, s} = \operatorname*{arg\,min}_{f \in \mathbb{R}^n} \left(\frac{1}{n_{\mathrm{lab}}} \sum_{i \in \Gamma} \bigl(f_i - y_i\bigr)^2 + \tau\, \langle f, L^s f\rangle\right).$$

Let $P_\Gamma \in \mathbb{R}^{n \times n}$ be the diagonal projection matrix with $(P_\Gamma)_{ii} = 1$ if $i \in \Gamma$ and $0$ otherwise. Because $G$ is connected, $\ker(L^s) = \operatorname{span}\{v_0\}$ where $v_0 = \mathbf{1}$ for $L = L_{n,\varepsilon}^{\mathrm{un}}$ and $v_0 = D^{1/2}\mathbf{1}$ for $L = L_{n,\varepsilon}^{\mathrm{sym}}$; in both cases $v_0$ has strictly positive entries, so $\langle v_0, P_\Gamma v_0\rangle > 0$ and the matrix $\frac{1}{n_{\mathrm{lab}}} P_\Gamma + \tau L^s$ is symmetric positive definite. The unique minimizer has closed form

$$\hat{f}_{\tau, s} = \left(\frac{1}{n_{\mathrm{lab}}} P_\Gamma + \tau L^s\right)^{-1} \left(\frac{1}{n_{\mathrm{lab}}} P_\Gamma y\right).$$

In the denoising case ($\Gamma = \{1, \dots, n\}$), $\hat{f}_{\tau, s} = (I + n\tau L^s)^{-1} y$ acts as a spectral low-pass filter attenuating the $k$-th Laplacian eigenmode by $(1 + n\tau (\lambda_k^{(n)})^s)^{-1}$.

## Depends on

- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](geometric-graph-laplacians.md)
- [The Laplacian of nonnegative weights is positive semidefinite](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)
- [Algebraic connectivity](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/algebraic-connectivity.md)

## Proof depends on

- [The Laplacian of nonnegative weights is positive semidefinite](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)
- [Algebraic connectivity](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/algebraic-connectivity.md)

## Sources

- M. M. Dunlop, D. Slepčev, A. M. Stuart, and M. Thorpe, [Large data and zero noise limits of graph-based semi-supervised learning algorithms](https://doi.org/10.1016/j.acha.2019.03.005), *Applied and Computational Harmonic Analysis* 49 (2020), 655–697, §2.
- A. Green, S. Balakrishnan, and R. J. Tibshirani, [Minimax optimal regression over Sobolev spaces via Laplacian regularization on neighborhood graphs](https://proceedings.mlr.press/v130/green21a.html), *Proceedings of the 24th International Conference on Artificial Intelligence and Statistics (AISTATS 2021)*, PMLR 130, 2021, 2602–2610, §2.
