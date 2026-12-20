# Hájek–Le Cam multivariate convolution theorem via limit experiments

If local experiments $\mathcal{E}_n$ converge weakly to the Gaussian shift experiment $\mathcal{G}_I$ ($I \succ 0$ on $\mathbb{R}^d$) and $(T_n)$ is a regular estimator sequence with limit law $L$ for $T_n - h$ under $P_{n, h}$, then $L = N_d(0, I^{-1}) * M$ for a unique Borel probability measure $M$ on $\mathbb{R}^d$.

Let $d \ge 1$, let $I \in \mathbb{R}^{d \times d}$ be symmetric positive definite ($I \succ 0$), and let $\mathcal{E}_n = (\mathcal{X}_n, \mathcal{A}_n, \{P_{n, h} : h \in \mathbb{R}^d\})$ converge weakly to the Gaussian shift experiment $\mathcal{G}_I = \{N_d(h, I^{-1}) : h \in \mathbb{R}^d\}$ (in particular, any LAN sequence with nonsingular Fisher information $I$). Suppose $(\rho_n)$ is a sequence of randomized (or deterministic) $\mathbb{R}^d$-valued estimators in $\mathcal{E}_n$ that is *regular*: there exists a Borel probability measure $L$ on $\mathbb{R}^d$ such that for every $h \in \mathbb{R}^d$, the shifted law of $T_n - h$ under $P_{n, h}$ (where $T_n \sim \rho_n(x, \cdot)$) converges weakly to $L$. Then:

1. There exists a unique Borel probability measure $M$ on $\mathbb{R}^d$ such that

$$
L = N_d(0, I^{-1}) * M.
$$

2. For every bowl-shaped loss function $\ell : \mathbb{R}^d \to [0, \infty)$, $\int_{\mathbb{R}^d} \ell\,dL \ge \int_{\mathbb{R}^d} \ell\,dN_d(0, I^{-1})$.

## Proof sketch

For each $h \in \mathbb{R}^d$, regularity says that the output laws $\rho_n P_{n, h}$ converge weakly on the Polish space $\mathbb{R}^d$ to the shifted measure $L_h = L * \delta_h$. By Le Cam's asymptotic representation theorem applied to $\mathcal{E}_n \to \mathcal{G}_I$, there exists a Markov kernel $\rho : \mathbb{R}^d \times \mathcal{B}(\mathbb{R}^d) \to [0, 1]$ in $\mathcal{G}_I$ such that $\rho N_d(h, I^{-1}) = L * \delta_h$ for every $h \in \mathbb{R}^d$.

Let $(X, T)$ be jointly distributed with $X \sim N_d(0, I^{-1})$ and $T \mid X \sim \rho(X, \cdot)$, and evaluate the characteristic function of $T - h$ under $N_d(h, I^{-1})$ using the exponential tilt density $\exp(h^\top I X - \frac{1}{2} h^\top I h)$:

$$
\phi_L(t) = \mathbb{E}_h\bigl[e^{i t^\top (T - h)}\bigr] = \mathbb{E}_0\Bigl[e^{i t^\top (T - X) + i t^\top (X - h) + h^\top I X - \frac{1}{2} h^\top I h}\Bigr] \qquad (t, h \in \mathbb{R}^d).
$$

Both sides extend holomorphically in $h \in \mathbb{C}^d$; evaluating at the imaginary shift $h = -i I^{-1} t$ cancels the $X$-terms in the exponent, leaving

$$
\phi_L(t) = e^{-\frac{1}{2} t^\top I^{-1} t} \, \mathbb{E}_0\bigl[e^{i t^\top (T - X)}\bigr] = \phi_{N_d(0, I^{-1})}(t)\,\phi_M(t) \qquad (t \in \mathbb{R}^d),
$$

where $M$ is the law of $T - X$ under $P_0 = N_d(0, I^{-1})$. By uniqueness of characteristic functions and nonvanishing of $\phi_{N_d(0, I^{-1})}(t) = e^{-\frac{1}{2} t^\top I^{-1} t} > 0$, $L = N_d(0, I^{-1}) * M$ with $M$ unique. Item (2) follows immediately from Anderson's lemma.

## Background

- [Hájek's convolution theorem](../hajek-convolution.md): the one-dimensional specialization proved directly from LAN and Le Cam's third lemma.

## Depends on

- [Weak convergence of statistical experiments](../weak-convergence-of-experiments/weak-convergence-of-experiments.md)
- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)
- [Weak convergence of LAN experiments to the Gaussian shift limit](../qmd-lan-and-le-cam-lemmas/lan-weak-convergence-to-gaussian-shift.md)
- [Anderson's lemma for Gaussian convolutions](anderson-lemma-for-gaussian-convolutions.md)

## Proof depends on

- [Le Cam's asymptotic representation theorem](../weak-convergence-of-experiments/asymptotic-representation-theorem.md)
- [Anderson's lemma for Gaussian convolutions](anderson-lemma-for-gaussian-convolutions.md)
- [Weak convergence of LAN experiments to the Gaussian shift limit](../qmd-lan-and-le-cam-lemmas/lan-weak-convergence-to-gaussian-shift.md)

## Sources

- J. Hájek, "A characterization of limiting distributions of regular estimates", *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 14 (1970), 323–330, [DOI:10.1007/BF00533669](https://doi.org/10.1007/BF00533669).
- L. Le Cam, "Limits of experiments", *Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability*, Vol. 1, University of California Press, 1972, 245–261, [Project Euclid](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Sixth-Berkeley-Symposium-on-Mathematical-Statistics-and-Probability/chapter/Limits-of-experiments/bsmsp/1200514104).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorems 8.8 and 9.4, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Theorem 83.5, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
