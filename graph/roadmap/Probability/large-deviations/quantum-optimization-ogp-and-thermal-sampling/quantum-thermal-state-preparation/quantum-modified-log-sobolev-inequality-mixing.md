# Quantum modified logarithmic Sobolev inequality and rapid mixing

A positive quantum modified logarithmic Sobolev constant $\alpha_1 > 0$ implies exponential decay of quantum relative entropy $D(e^{t\mathcal{L}}(\rho) \| \sigma) \le e^{-\alpha_1 t} D(\rho \| \sigma)$, improving trace-distance mixing from $O(N)$ to $O(\log N)$ on $N$-qubit systems.

Let $(\mathcal{T}_t = e^{t\mathcal{L}})_{t \ge 0}$ be a primitive quantum Markov semigroup on $\mathcal{L}(\mathcal{H})$ with full-rank stationary state $\sigma > 0$. For any full-rank density operator $\rho > 0$, let $D(\rho \| \sigma) := \operatorname{Tr}(\rho (\log \rho - \log \sigma))$ be the Umegaki quantum relative entropy, and define the **entropy production** $\mathrm{EP}(\rho) := -\left.\frac{d}{dt}\right|_{t=0} D(\mathcal{T}_t(\rho) \| \sigma) = -\operatorname{Tr}\bigl(\mathcal{L}(\rho)(\log \rho - \log \sigma)\bigr) \ge 0$.

The semigroup satisfies the **quantum modified logarithmic Sobolev inequality (MLSI)** with constant $\alpha_1 > 0$ (where $\alpha_1 = 2 \alpha_{\mathrm{LS}_1}$ in the convention of Kastoryano and Temme 2013, §III) if $\mathrm{EP}(\rho) \ge \alpha_1 D(\rho \| \sigma)$ for every full-rank density operator $\rho$. Under this inequality, for all density operators $\rho$ and all $t \ge 0$,

$$
D\bigl(e^{t\mathcal{L}}(\rho) \| \sigma\bigr) \le e^{-\alpha_1 t} \, D(\rho \| \sigma), \qquad \bigl\|e^{t\mathcal{L}}(\rho) - \sigma\bigr\|_1 \le \sqrt{2 \log\|\sigma^{-1}\|_\infty} \, e^{-\alpha_1 t / 2}.
$$

In particular, for an $N$-qubit Gibbs state with $\log\|\sigma^{-1}\|_\infty = O(N)$, a system-size-independent $\alpha_1 = \Omega(1)$ yields rapid mixing in time $t_{\mathrm{mix}}(\varepsilon) = O\bigl(\alpha_1^{-1} \log(N / \varepsilon^2)\bigr)$.

## Depends on

- [Quantum spectral gap and chi-square mixing time bound](quantum-spectral-gap-and-chi-square-mixing.md)
- [Log-Sobolev constant of a finite Markov kernel](../../../markov-chains/dirichlet-forms/log-sobolev-constant.md)
- [Logarithmic Sobolev inequality](../../../concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)

## Proof depends on

- [Quantum spectral gap and chi-square mixing time bound](quantum-spectral-gap-and-chi-square-mixing.md)
- [Log-Sobolev constant of a finite Markov kernel](../../../markov-chains/dirichlet-forms/log-sobolev-constant.md)

## Sources

- M. J. Kastoryano and K. Temme, *Quantum logarithmic Sobolev inequalities and rapid mixing*, Journal of Mathematical Physics 54(5) (2013), 052202, Theorem 22 (Eqs. (105)–(106)) and §III, [DOI:10.1063/1.4804995](https://doi.org/10.1063/1.4804995).
