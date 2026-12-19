# Second-order symmetric Suzuki–Trotter PIMC discretization error

Replacing asymmetric Lie–Trotter slices by symmetric Strang–Suzuki slices $e^{-\Delta\tau H_1 / 2} e^{-\Delta\tau H_2} e^{-\Delta\tau H_1 / 2}$ eliminates the first-order discretization error and bounds the partition-function error by $O(\beta^3 / M^2)$.

Let $H = H_1 + H_2$ be a sum of two Hermitian operators on a finite-dimensional Hilbert space $\mathcal{H}$, fix $\beta > 0$, and for an integer $M \ge 1$ set $\Delta\tau := \beta / M$ and

$$
S_2(\Delta\tau) := e^{-\frac{\Delta\tau}{2} H_1} \, e^{-\Delta\tau H_2} \, e^{-\frac{\Delta\tau}{2} H_1}, \qquad Z_M^{\mathrm{sym}}(\beta) := \operatorname{Tr}\bigl(S_2(\Delta\tau)^M\bigr).
$$

Then $S_2(\Delta\tau)$ is Hermitian positive definite, $Z_M^{\mathrm{sym}}(\beta) > 0$, and there exists a constant $C$ depending only on the nested commutators $[H_1, [H_1, H_2]]$ and $[H_2, [H_2, H_1]]$ (bounded by $\frac{1}{24}\|[H_1, [H_1, H_2]]\| + \frac{1}{12}\|[H_2, [H_2, H_1]]\|$) such that

$$
\bigl|Z_M^{\mathrm{sym}}(\beta) - Z(\beta)\bigr| \le \frac{C \, \beta^3}{M^2} \, e^{\beta(\|H_1\| + \|H_2\|)} \dim(\mathcal{H}),
$$

and the Helmholtz free-energy approximation $F_M^{\mathrm{sym}}(\beta) := -\frac{1}{\beta} \log Z_M^{\mathrm{sym}}(\beta)$ satisfies $|F_M^{\mathrm{sym}}(\beta) - F(\beta)| = O(\beta^2 / M^2)$ as $M \to \infty$.

## Depends on

- [Local error of Lie and Strang splitting](../../../../Analysis/numerical-analysis/operator-splitting/local-error-of-lie-and-strang-splitting.md)
- [Suzuki–Trotter path-integral QMC worldline mapping](suzuki-trotter-path-integral-worldline-mapping.md)
- [Error bound for the r-step Lie–Trotter product](../../../../Analysis/operator-algebras/exponential-limits-and-the-lie-trotter-formula/lie-trotter-error-bounds/norm-trotter-step-pow-sub-exp-le.md)

## Proof depends on

- [Suzuki–Trotter path-integral QMC worldline mapping](suzuki-trotter-path-integral-worldline-mapping.md)
- [Error bound for the r-step Lie–Trotter product](../../../../Analysis/operator-algebras/exponential-limits-and-the-lie-trotter-formula/lie-trotter-error-bounds/norm-trotter-step-pow-sub-exp-le.md)

## Sources

- M. Suzuki, *Generalized Trotter's formula and systematic approximants of exponential operators and inner derivations with applications to many-body problems*, Communications in Mathematical Physics 51(2) (1976), 183–190, Theorem 2, [DOI:10.1007/BF01609348](https://doi.org/10.1007/BF01609348).
- H. De Raedt and B. De Raedt, *Applications of the generalized Trotter formula*, Physical Review A 28(6) (1983), 3575–3580, §II, [DOI:10.1103/PhysRevA.28.3575](https://doi.org/10.1103/PhysRevA.28.3575).
