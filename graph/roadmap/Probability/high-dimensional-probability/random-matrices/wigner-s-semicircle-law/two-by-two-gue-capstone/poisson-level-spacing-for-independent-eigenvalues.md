# Exponential gap density for decoupled diagonal matrices (beta = 0)

When all off-diagonal couplings vanish in an $N \times N$ diagonal matrix $H_0 = \operatorname{diag}(X_1, \dots, X_N)$ with i.i.d. smooth-density entries ($\beta = 0$), the locally unfolded bulk eigenvalues converge to a unit-intensity Poisson point process whose consecutive spacing density is $p_{\mathrm{Poi}}(s) = e^{-s}$ with $p_{\mathrm{Poi}}(0) = 1 > 0$.

Let $X_1, X_2, \dots$ be i.i.d. real random variables with common probability density $\rho : \mathbb{R} \to [0, \infty)$ that is continuous and strictly positive at a bulk energy $E \in \mathbb{R}$ ($\rho(E) > 0$), and form the $N \times N$ decoupled diagonal matrix $H_{0,N} := \operatorname{diag}(X_1, \dots, X_N)$ (for instance $X_k \sim \mathcal{N}(0, 1)$, where $\rho(E) = (2\pi)^{-1/2} e^{-E^2/2} > 0$). Consider the locally unfolded eigenvalue point process around $E$,

$$
\Xi_N^{(E)} := \sum_{k=1}^N \delta_{N \rho(E)(X_k - E)}.
$$

1. **Poisson point process limit:** As $N \to \infty$, $\Xi_N^{(E)}$ converges weakly (in the vague topology on locally finite counting measures on $\mathbb{R}$) to a homogeneous Poisson point process $\Pi$ on $\mathbb{R}$ of intensity $1$.
2. **Exponential consecutive spacing density:** For the limiting $\beta = 0$ process $\Pi$, the inter-point spacings are i.i.d. $\operatorname{Exp}(1)$ with normalized gap density

    $$
    p_{\mathrm{Poi}}(s) = e^{-s}, \qquad s \ge 0,
    $$

    satisfying $\int_0^\infty p_{\mathrm{Poi}}(s)\, ds = 1$, $\int_0^\infty s\, p_{\mathrm{Poi}}(s)\, ds = 1$, and $p_{\mathrm{Poi}}(0) = 1 > 0$. Thus, unlike the quadratic repulsion $p_{\mathrm{GUE}}(s) \sim (32/\pi^2) s^2$ induced by off-diagonal matrix coupling, independent eigenvalues exhibit level clustering with maximum density at zero spacing.

## Depends on

- [Poisson point process with finite intensity](../../../../point-processes/poisson-point-processes/poisson-point-process.md)
- [Exponential interarrival times of a Poisson process](../../../../point-processes/poisson-processes/has-law-interarrival.md)
- [Exponential density as an indicator on the half-line](../../../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/gamma-pdfreal-one-eq-indicator.md)

## Proof depends on

- [Poisson point process with finite intensity](../../../../point-processes/poisson-point-processes/poisson-point-process.md)
- [Exponential interarrival times of a Poisson process](../../../../point-processes/poisson-processes/has-law-interarrival.md)
- [Exponential density as an indicator on the half-line](../../../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/gamma-pdfreal-one-eq-indicator.md)

## Sources

- M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Academic Press (2004), [Academic Press](https://shop.elsevier.com/books/random-matrices/mehta/978-0-12-088409-4), Chapter 1, Section 1.5 and Chapter 16.
- P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs 34, Princeton University Press (2010), [Princeton University Press](https://doi.org/10.1515/9781400835416), Chapter 1, Section 1.3 and Chapter 8.
