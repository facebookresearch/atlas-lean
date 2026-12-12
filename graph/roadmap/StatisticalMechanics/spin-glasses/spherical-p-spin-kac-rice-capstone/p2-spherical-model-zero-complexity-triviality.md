# Zero annealed complexity and topological triviality for p = 2

For $p = 2$ the Auffinger–Ben Arous–Černý formulas give $\mathbb{E}[\mathrm{Crt}_N(\mathbb{R})] = 2N$ at every finite $N$, matching the eigenvector count, and the total complexity is never positive.

Consider the pure spherical $2$-spin Hamiltonian $H_{N, 2}(\sigma) = \frac{1}{2}\langle \sigma, M \sigma\rangle$ on $S^{N-1}(\sqrt{N})$ with $W_N = \frac{1}{2} M \sim \mathrm{GOE}^N$ normalized to semicircle support $[-\sqrt{2}, \sqrt{2}]$.

**Theorem (Auffinger–Ben Arous–Černý, 2013, Remarks 2.3 and 2.11).**

1. (Exact finite-$N$ Kac–Rice collapse.) Setting $p = 2$ in the Auffinger–Ben Arous–Černý exact finite-$N$ formulas yields $(p - 1)^{N/2} = 1$, $\sqrt{2 / p} = 1$, $\frac{p - 2}{2 p} = 0$, and $\sqrt{\frac{p}{2(p - 1)}} = 1$. Therefore, for every integer $N \ge 2$, every Borel set $B \subset \mathbb{R}$, and every $k \in \{0, 1, \dots, N - 1\}$:

$$
\mathbb{E}\bigl[\operatorname{Crt}_{N, k}(B)\bigr] = 2\, \mathbb{P}_{\mathrm{GOE}^N}\bigl(\lambda_k^N \in B\bigr),
\qquad
\mathbb{E}\bigl[\operatorname{Crt}_{N}(B)\bigr] = 2 N \int_{B} \rho_N(x)\, dx.
$$

In particular, for $B = \mathbb{R}$, $\mathbb{E}[\operatorname{Crt}_{N, k}(\mathbb{R})] = 2$ and $\mathbb{E}[\operatorname{Crt}_N(\mathbb{R})] = 2N$ identically for every $N \ge 2$, matching the exact deterministic eigenvector count.

2. (Remark 2.11.) The case $p = 2$ is particular since the total complexity is then always non positive.

## Depends on

- [Auffinger–Ben Arous–Černý exact finite-N complexity identities](../kac-rice-and-random-landscapes/auffinger-ben-arous-cerny-exact-finite-n-formula.md): exact finite-$N$ Kac–Rice formulas for $\mathbb{E}[\mathrm{Crt}_{N,k}(B)]$ and $\mathbb{E}[\mathrm{Crt}_N(B)]$
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../kac-rice-and-random-landscapes/auffinger-ben-arous-cerny-annealed-complexity.md): asymptotic annealed complexities $\Theta_p(u)$ and $\Theta_{k,p}(u)$
- [Eigenvector classification of critical points in the spherical 2-spin model](p2-spherical-model-eigenvector-critical-points.md): exact algebraic verification that $\mathrm{Crt}_N(\mathbb{R}) = 2N$ a.s.

## Proof depends on

- [Auffinger–Ben Arous–Černý exact finite-N complexity identities](../kac-rice-and-random-landscapes/auffinger-ben-arous-cerny-exact-finite-n-formula.md): direct substitution of $p = 2$ into the finite-$N$ identities
- [Eigenvector classification of critical points in the spherical 2-spin model](p2-spherical-model-eigenvector-critical-points.md): cross-check against the $2N$ simple eigenvectors of $M$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Remarks 2.3 and 2.11, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
