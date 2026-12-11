# Ruelle–Perron–Frobenius theorem on mixing subshifts of finite type

For a real Hölder potential $\varphi$ on a topologically mixing one-sided SFT, the transfer operator $\mathcal{L}_\varphi$ has a simple strictly positive leading eigenvalue $\lambda = e^{P(\varphi)}$ separated by a spectral gap from the rest of its spectrum, with a strictly positive Hölder eigenfunction $h$ and unique conformal eigenmeasure $\nu$.

Let $(\Sigma_A^+, \sigma)$ be a topologically mixing one-sided SFT ($A$ essential and primitive) and let $\varphi \in \mathcal{F}_\theta(\Sigma_A^+, \mathbb{R})$ ($\theta \in (0, 1)$).

**Leading eigenvalue, eigenfunction, and conformal measure.** There exist a unique real number $\lambda > 0$, a unique strictly positive function $h \in \mathcal{F}_\theta(\Sigma_A^+, (0, \infty))$, and a unique Borel probability measure $\nu$ on $\Sigma_A^+$ such that

$$
\mathcal{L}_\varphi h = \lambda h, \qquad \mathcal{L}_\varphi^* \nu = \lambda \nu, \qquad \int_{\Sigma_A^+} h\,d\nu = 1.
$$

**Shift-invariant probability measure.** The measure $\mu_\varphi = h\,\nu$ is a $\sigma$-invariant Borel probability measure on $\Sigma_A^+$, since for every $f \in C(\Sigma_A^+)$,

$$
\int (f \circ \sigma) h\,d\nu = \lambda^{-1} \int \mathcal{L}_\varphi\bigl((f \circ \sigma) h\bigr)\,d\nu = \lambda^{-1} \int f\,(\mathcal{L}_\varphi h)\,d\nu = \int f h\,d\nu.
$$

**Spectral gap and exponential convergence.** Viewed on $\mathcal{F}_\theta(\Sigma_A^+, \mathbb{C})$, $\lambda$ is a simple isolated eigenvalue and there exists $\rho \in (0, \lambda)$ such that

$$
\operatorname{spec}(\mathcal{L}_\varphi) \setminus \{\lambda\} \subset \{z \in \mathbb{C} : |z| \le \rho\}.
$$

Consequently, for every $f \in C(\Sigma_A^+)$, $\lambda^{-n} \mathcal{L}_\varphi^n f \to \bigl(\int f\,d\nu\bigr) h$ uniformly on $\Sigma_A^+$, and for every $f \in \mathcal{F}_\theta(\Sigma_A^+)$ and every $\rho' \in (\rho, \lambda)$, the convergence holds in $\|\cdot\|_\theta$ at exponential rate $O((\rho' / \lambda)^n)$.

## Depends on

- [Ruelle–Perron–Frobenius transfer operator](ruelle-perron-frobenius-transfer-operator.md)
- [Lasota–Yorke inequality for the Ruelle transfer operator](lasota-yorke-inequality-for-ruelle-operator.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Proof depends on

- [Ruelle–Perron–Frobenius transfer operator](ruelle-perron-frobenius-transfer-operator.md)
- [Lasota–Yorke inequality for the Ruelle transfer operator](lasota-yorke-inequality-for-ruelle-operator.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Sources

- D. Ruelle, *Statistical mechanics of a one-dimensional lattice gas*, Comm. Math. Phys. 9(4) (1968), 267–278, [Springer](https://doi.org/10.1007/BF01654281).
- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, 2nd rev. ed., Lecture Notes in Mathematics 470, Springer (2008), Theorem 1.7, [Springer](https://doi.org/10.1007/978-3-540-77695-6).
- W. Parry and M. Pollicott, *Zeta Functions and the Periodic Orbit Structure of Hyperbolic Dynamics*, Astérisque 187–188 (1990), Theorem 2.2, [NUMDAM](https://www.numdam.org/item/AST_1990__187-188__1_0/).
