# Rotation sensitivity and Hermite weights in Gaussian space

Let $d \ge 1$ and endow $\mathbb{R}^d$ with the standard Gaussian distribution $N(0, 1)^d$. For $\rho \in [-1, 1]$, $\mathbb{R}^d$-valued random variables $X, Y$ are *$\rho$-correlated Gaussians* when they are jointly Gaussian with mean zero, each of $X$ and $Y$ is standard Gaussian, $\mathbb{E}[X_i Y_i] = \rho$ for every $i$ and $\mathbb{E}[X_i Y_j] = 0$ for $i \ne j$.

- **Rotation sensitivity.** For a measurable $f : \mathbb{R}^d \to \{-1, 1\}$ and $\varepsilon \in \mathbb{R}$,

    $$\mathrm{RS}_f(\varepsilon) = \Pr[f(X) \ne f(Y)], \qquad X, Y \text{ $\cos(\varepsilon)$-correlated Gaussians}.$$

    For the $\pm 1$-indicator $f$ of a set $A \subseteq \mathbb{R}^d$ it is the probability that one of $X, Y$ lies in $A$ and the other does not.
- **Hermite weights.** Every square-integrable $f : \mathbb{R}^d \to \mathbb{R}$ has the following expansion in Gaussian $L^2$, with equality in mean square rather than at every $x$: $f(x) = \sum_{\beta \in \mathbb{N}^d} \widehat{f}(\beta) \prod_{i=1}^d h_{\beta_i}(x_i)$ in the normalized Hermite polynomials $h_j$ of degree $j$; the $\widehat{f}(\beta)$ are its Hermite coefficients. For $k \in \mathbb{N} \cup \{0\}$, the Hermite weight of $f$ at degree $k$ is $\mathrm{W}^k[f] = \sum_{|\beta| = k} \widehat{f}(\beta)^2$, where $|\beta| = \beta_1 + \dots + \beta_d$, and its tail weight beyond degree $k$ is $\mathrm{W}^{>k}[f] = \sum_{j > k} \mathrm{W}^j[f]$. In particular $\operatorname{Var}[f] = \mathrm{W}^{>0}[f]$, and $\mathrm{W}^{>k}[f]$ is the least value of $\mathbb{E}[(f - p)^2]$ over polynomials $p$ of degree at most $k$.

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: Section 2 (the standard Gaussian distribution), Definitions 2.1 and 2.2 (Section 2.1) and Section 2.4 with Definition 2.8.
