# Lasota–Yorke inequality for the Ruelle transfer operator

On the Banach space $\mathcal{F}_\theta(\Sigma_A^+)$ of $\theta$-Hölder observables, iterates of the Ruelle transfer operator contract the Hölder seminorm by $\theta^n \|\mathcal{L}_\varphi^n \mathbf{1}\|_\infty$ up to a uniform supremum-norm multiple, establishing quasi-compactness.

Let $(\Sigma_A^+, \sigma)$ be a topologically mixing one-sided SFT, let $\theta \in (0, 1)$, and let $\varphi \in \mathcal{F}_\theta(\Sigma_A^+, \mathbb{R})$ be a real $\theta$-Hölder potential.

**Bounded distortion.** For all $n \ge 1$, all $x, y \in \Sigma_A^+$ with $x_0 = y_0$, and every admissible word $a_0 \dots a_{n-1}$ with $A_{a_{n-1}, x_0} = 1$,

$$
\bigl|S_n \varphi(a_0 \dots a_{n-1} x) - S_n \varphi(a_0 \dots a_{n-1} y)\bigr| \le \frac{\theta}{1 - \theta}\,|\varphi|_\theta\,d_\theta(x, y).
$$

**Lasota–Yorke / Doeblin–Fortet inequality.** Set

$$
C_\varphi = \frac{\theta}{1 - \theta}\,|\varphi|_\theta\,\exp\!\left(\frac{\theta}{1 - \theta}\,|\varphi|_\theta\right) < \infty.
$$

Then for every $f \in \mathcal{F}_\theta(\Sigma_A^+)$ and every $n \ge 1$ (controlling pairs with $x_0 = y_0$ by bounded distortion and pairs with $x_0 \neq y_0$, where $d_\theta(x, y) = 1$, by $2 \|\mathcal{L}_\varphi^n \mathbf{1}\|_\infty \|f\|_\infty$),

$$
|\mathcal{L}_\varphi^n f|_\theta \le \|\mathcal{L}_\varphi^n \mathbf{1}\|_\infty \Bigl(\theta^n |f|_\theta + \max(C_\varphi, 2)\,\|f\|_\infty\Bigr).
$$

Since the closed unit ball of $\mathcal{F}_\theta(\Sigma_A^+)$ is compact in $C(\Sigma_A^+)$ by Arzelà–Ascoli, Hennion's refinement of the Ionescu-Tulcea–Marinescu theorem implies that $\mathcal{L}_\varphi$ is quasi-compact on $\mathcal{F}_\theta(\Sigma_A^+)$ with essential spectral radius at most $\theta\,\rho(\mathcal{L}_\varphi)$.

## Depends on

- [Ruelle–Perron–Frobenius transfer operator](ruelle-perron-frobenius-transfer-operator.md)

## Proof depends on

- [Ruelle–Perron–Frobenius transfer operator](ruelle-perron-frobenius-transfer-operator.md)
- [One-sided mixing subshifts of finite type and Hölder potentials](one-sided-subshift-of-finite-type-and-holder-potentials.md)

## Sources

- W. Parry and M. Pollicott, *Zeta Functions and the Periodic Orbit Structure of Hyperbolic Dynamics*, Astérisque 187–188 (1990), Chapter 2, [NUMDAM](https://www.numdam.org/item/AST_1990__187-188__1_0/).
- H. Hennion, *Sur un théorème spectral et son application aux noyaux lipchitziens*, Proc. Amer. Math. Soc. 118(2) (1993), 627–634, [AMS](https://doi.org/10.1090/S0002-9939-1993-1129880-8).
- V. Baladi, *Positive Transfer Operators and Decay of Correlations*, World Scientific (2000), Chapter 1, [World Scientific](https://doi.org/10.1142/3657).
- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, 2nd rev. ed., Springer (2008), Chapter 1, [Springer](https://doi.org/10.1007/978-3-540-77695-6).
