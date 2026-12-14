# Annealed critical-point complexity below the trivialization field

Below the external-field threshold, the expected number of critical points of a mixed spherical Hamiltonian has an explicit positive exponential rate that decreases continuously to zero at the threshold.

Use the external-field mixed spherical Hamiltonian and total critical-point count $\mathcal{N}_N$ from [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md). Assume $\xi''>\xi'>0$, and define

$$
h_c:=\sqrt{\xi''-\xi'},
\qquad
a:=\frac{\xi'}{\xi''}\in(0,1).
$$

**Theorem (Belius–Černý–Nakajima–Schmidt, 2022, Theorem 1.2(ii)).** For $0\le h\le h_c$,

$$
\lim_{N\to\infty}\frac1N\log\mathbb{E}[\mathcal{N}_N]
=
\begin{cases}
\dfrac12\log\dfrac{\xi''}{\xi'}-\dfrac{h^2}{2\xi'},
& 0\le h\le h_c\sqrt{a},\\[9pt]
\dfrac12\left(\dfrac{h^2}{h_c^2}-1-\log\dfrac{h^2}{h_c^2}\right),
& h_c\sqrt{a}<h\le h_c.
\end{cases}
$$

At $h=h_c$ the rate is $0$. For comparison, when $h>h_c$, the same Laplace principle and the supercritical maximizer give

$$
\lim_{N\to\infty}\frac1N\log\mathbb{E}[\mathcal{N}_N]=0.
$$

## Depends on

- [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md): exact expectation as a two-dimensional integral
- [Field-regime maximizers of the external-field Kac–Rice exponent](external-field-kac-rice-exponent-maximizers.md): the maximum of $F$ in the two subcritical regimes

## Proof depends on

- [Field-regime maximizers of the external-field Kac–Rice exponent](external-field-kac-rice-exponent-maximizers.md): substitution of the explicit maximum into the Laplace exponent
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): uniform exponential control of the GOE density and the tails of $F$

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, Theorem 1.2(ii) and equations (4.33)–(4.34), [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
