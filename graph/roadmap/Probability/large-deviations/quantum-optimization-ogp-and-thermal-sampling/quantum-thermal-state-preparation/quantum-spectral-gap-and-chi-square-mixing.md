# Quantum spectral gap and chi-square mixing time bound

For a primitive quantum Markov semigroup satisfying KMS detailed balance with respect to $\sigma$ and spectral gap $\lambda > 0$, the quantum $\chi^2$-divergence decays as $e^{-2\lambda t}$, bounding trace-distance mixing by $\frac{1}{2\lambda} \log(\|\sigma^{-1}\| / \varepsilon^2)$.

Let $(\mathcal{T}_t = e^{t\mathcal{L}})_{t \ge 0}$ be a primitive quantum Markov semigroup on $\mathcal{L}(\mathcal{H})$ ($d = \dim \mathcal{H} \ge 2$) with unique full-rank stationary state $\sigma > 0$ ($\lambda_{\min}(\sigma) = \|\sigma^{-1}\|_\infty^{-1} > 0$) satisfying KMS detailed balance. Define the **quantum KMS $\chi^2$-divergence** and **Dirichlet form** for any density operator $\rho$ and Hermitian observable $X$ by

$$
\chi_\sigma^2(\rho) := \operatorname{Tr}\!\left((\rho - \sigma) \sigma^{-1/2} (\rho - \sigma) \sigma^{-1/2}\right), \qquad \mathcal{E}(X, X) := -\langle X, \mathcal{L}^\dagger(X) \rangle_{\mathrm{KMS}} \ge 0.
$$

Let $\lambda := \inf\{\mathcal{E}(X, X) / \operatorname{Var}_{\sigma, \mathrm{KMS}}(X) : X = X^\dagger, \, \operatorname{Var}_{\sigma, \mathrm{KMS}}(X) > 0\} > 0$ be the **quantum spectral gap** (where $\operatorname{Var}_{\sigma, \mathrm{KMS}}(X) = \langle X - \operatorname{Tr}(\sigma X)I, X - \operatorname{Tr}(\sigma X)I \rangle_{\mathrm{KMS}}$). Then for every initial density matrix $\rho$ and every $t \ge 0$:

$$
\chi_\sigma^2\bigl(e^{t\mathcal{L}}(\rho)\bigr) \le e^{-2\lambda t} \, \chi_\sigma^2(\rho), \qquad \bigl\|e^{t\mathcal{L}}(\rho) - \sigma\bigr\|_1 \le \sqrt{\|\sigma^{-1}\|_\infty} \, e^{-\lambda t}.
$$

Hence the trace-distance mixing time satisfies $t_{\mathrm{mix}}(\varepsilon) \le \frac{1}{2\lambda} \log\bigl(\|\sigma^{-1}\|_\infty / \varepsilon^2\bigr)$ for every $\varepsilon \in (0, 1)$.

## Proof sketch

Write $X_t := \sigma^{-1/2} (\rho_t - \sigma) \sigma^{-1/2}$, so $\chi_\sigma^2(\rho_t) = \operatorname{Var}_{\sigma, \mathrm{KMS}}(X_t)$ and KMS detailed balance gives $\frac{d}{dt} \chi_\sigma^2(\rho_t) = -2 \mathcal{E}(X_t, X_t) \le -2\lambda \chi_\sigma^2(\rho_t)$. Grönwall's inequality yields $\chi_\sigma^2(\rho_t) \le e^{-2\lambda t} \chi_\sigma^2(\rho_0)$. By Cauchy–Schwarz, $\|\rho_t - \sigma\|_1^2 \le \chi_\sigma^2(\rho_t)$, and for every density operator $\rho_0$, $\chi_\sigma^2(\rho_0) \le \|\sigma^{-1}\|_\infty - 1 \le \|\sigma^{-1}\|_\infty$.

## Depends on

- [Quantum GNS and KMS detailed balance for thermal semigroups](quantum-kms-and-gns-detailed-balance.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../../markov-chains/dirichlet-forms/spectral-gap.md)
- [Chi-square contraction and pointwise transition bounds for reversible chains](../../../markov-chains/mixing-time-bounds/spectral-bounds-on-mixing-times/chi-square-contraction-reversible-chain.md)

## Proof depends on

- [Quantum GNS and KMS detailed balance for thermal semigroups](quantum-kms-and-gns-detailed-balance.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../../markov-chains/dirichlet-forms/spectral-gap.md)
- [Chi-square contraction and pointwise transition bounds for reversible chains](../../../markov-chains/mixing-time-bounds/spectral-bounds-on-mixing-times/chi-square-contraction-reversible-chain.md)

## Sources

- K. Temme, M. J. Kastoryano, M. B. Ruskai, M. M. Wolf, and F. Verstraete, *The $\chi^2$-divergence and mixing times of quantum Markov processes*, Journal of Mathematical Physics 51(12) (2010), 122201, Theorems 9 and 11, [DOI:10.1063/1.3511335](https://doi.org/10.1063/1.3511335).
