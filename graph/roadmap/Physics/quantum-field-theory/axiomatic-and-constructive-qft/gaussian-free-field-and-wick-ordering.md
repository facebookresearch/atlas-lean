# Euclidean Gaussian free field measure and Wick ordering

For $m > 0$, Minlos's theorem constructs the massive Euclidean Gaussian free field measure $d\mu_C$ on $\mathcal{S}'(\mathbb{R}^d)$ with covariance $C = (-\Delta + m^2)^{-1}$, and in $d = 2$ Wick ordering defines $:\phi^n:_C$ in $L^p(d\mu_C)$.

Fix dimension $d \ge 1$ and mass $m > 0$. The free Euclidean covariance operator $C = (-\Delta + m^2)^{-1}$ acts continuously on $\mathcal{S}(\mathbb{R}^d)$ and is strictly positive and continuous on the nuclear space $\mathcal{S}(\mathbb{R}^d)$, with Fourier multiplier $(|p|^2 + m^2)^{-1}$.

1. **Gaussian free field measure:** By the Bochner–Minlos theorem, there exists a unique centered Borel probability measure $d\mu_C$ on the tempered distribution space $\mathcal{S}'(\mathbb{R}^d)$ whose characteristic functional is

$$
\int_{\mathcal{S}'(\mathbb{R}^d)} e^{i \phi(f)}\, d\mu_C(\phi) = \exp\!\left(-\frac{1}{2} \langle f, C f \rangle_{L^2(\mathbb{R}^d)}\right) \qquad (f \in \mathcal{S}(\mathbb{R}^d)).
$$

The moments of $d\mu_C$ satisfy all Osterwalder–Schrader axioms and reconstruct the massive free real scalar Wightman field of mass $m$.
2. **Two-dimensional Wick ordering:** For $d \ge 2$, the covariance kernel $C(x - y)$ diverges as $x \to y$ (logarithmically in $d = 2$: $C(x) = -\frac{1}{2\pi} \log|x| + O(1)$), so $\phi$ is almost surely not a function. Let $\phi_\kappa = \chi_\kappa * \phi$ be an ultraviolet-regularized field with smooth mollifier $\chi_\kappa$ of cutoff scale $\kappa > 0$ and pointwise variance $c_\kappa = \langle \chi_\kappa, C \chi_\kappa \rangle$. For each integer $n \ge 0$ and real test function $g \in C_c^\infty(\mathbb{R}^2)$, the **Wick-ordered monomial** is defined using the monic probabilists' Hermite polynomials $\operatorname{He}_n(t) = (-1)^n e^{t^2/2} \frac{d^n}{dt^n} e^{-t^2/2}$ (so $\operatorname{He}_2(t) = t^2 - 1$ and $:\!\phi_\kappa^2\!:_C = \phi_\kappa^2 - c_\kappa$) by

$$
\int_{\mathbb{R}^2} g(x)\, :\!\phi_\kappa(x)^n\!:_C\, dx = \int_{\mathbb{R}^2} g(x)\, c_\kappa^{n/2} \operatorname{He}_n\!\left(c_\kappa^{-1/2} \phi_\kappa(x)\right) dx.
$$

In $d = 2$, because $C \in L^p_{\mathrm{loc}}(\mathbb{R}^2)$ for all $1 \le p < \infty$, this integral converges in every $L^p(d\mu_C)$ ($1 \le p < \infty$) as $\kappa \to \infty$ to a cutoff-independent random variable $\int g(x)\,:\!\phi(x)^n\!:_C\,dx$.

## Depends on

- [Osterwalder–Schrader axioms and reflection positivity](osterwalder-schrader-axioms-and-reflection-positivity.md)
- [A free real scalar field with a finite mode cutoff](../free-scalar-field/finite-mode-scalar-field.md)

## Proof depends on

- [Osterwalder–Schrader axioms and reflection positivity](osterwalder-schrader-axioms-and-reflection-positivity.md)

## Sources

- J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987. https://doi.org/10.1007/978-1-4612-4728-9, Chapter 6, §6.2 and Chapter 8, §8.5, Theorem 8.5.3 (Gaussian free field and $L^p$ convergence of Wick powers in $d = 2$).
- B. Simon, *The $P(\phi)_2$ Euclidean (Quantum) Field Theory*, Princeton Series in Physics, Princeton University Press, 1974. https://doi.org/10.1515/9781400868759, Chapter I and Chapter V, Theorem V.3 (Minlos measure and Hermite Wick renormalization).
