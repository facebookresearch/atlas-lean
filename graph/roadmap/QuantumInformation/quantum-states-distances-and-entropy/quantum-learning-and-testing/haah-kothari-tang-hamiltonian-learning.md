# Haah–Kothari–Tang: optimal learning of local Hamiltonians from high-temperature Gibbs states

Haah, Kothari and Tang showed that the coefficients of a low-intersection Hamiltonian in distinct non-identity Pauli terms can be learned to sup-norm accuracy $\varepsilon$ from $O(\log(n/\delta)/(\beta^2\varepsilon^2))$ copies of its Gibbs state below a critical inverse temperature, and that this is optimal for worst-case Hamiltonians.

**Theorem (Haah–Kothari–Tang, 2022).** Fix constants $k$ and $\mathfrak{d}$. Let $H = \sum_{a=1}^{M} \lambda_a E_a$ on $n$ qubits, where the known operators $E_a$ are distinct non-identity Pauli operators (tensor products of $I, X, Y, Z$ other than $I^{\otimes n}$), each supported on at most $k$ qubits, each support meeting the supports of at most $\mathfrak{d}$ other terms (a low-intersection Hamiltonian), and the unknown coefficients satisfy $\lambda_a \in [-1, 1]$. Let $\rho_\beta = e^{-\beta H}/\mathrm{tr}\, e^{-\beta H}$.

(a) *Upper bound.* There is a critical inverse temperature $\beta_c > 0$ depending only on $k$ and $\mathfrak{d}$ such that for every $\beta \in (0, \beta_c)$, every $\varepsilon > 0$ and every $\delta \in (0, 1)$, an algorithm given

$$
O\Bigl(\frac{1}{\beta^2\varepsilon^2} \log\frac{n}{\delta}\Bigr)
$$

copies of $\rho_\beta$ outputs $\hat\lambda$ with $\max_a |\hat\lambda_a - \lambda_a| \le \varepsilon$ with probability at least $1 - \delta$, in time linear in the number of copies times $n$; learning to $\ell_2$ error $\varepsilon$ with $O\bigl(\frac{n}{\beta^2 \varepsilon^2}\log\frac{n}{\delta}\bigr)$ copies follows (for low-intersection Hamiltonians $M = O(n)$).

(b) *Lower bound (minimax over a hard family).* For every $\varepsilon \in (0, 1/6]$, $\beta > 0$, $\delta \in (0, 1/3]$ and $N \ge 1$, there is an explicit family $\mathcal{F}$ of $N + 1$ two-local Hamiltonians of this form on $2N$ qubits — partitioned into $N$ disjoint two-qubit pairs (blocks), each pair carrying commuting $Z \otimes I$, $I \otimes Z$, and $Z \otimes Z$ Pauli terms (so every qubit lies in one pair and in at most two Pauli terms) with coefficient vectors separated by $3\varepsilon$ in $\ell_\infty$ between the null and alternate pairs (rescaling the source's separation parameter $\varepsilon' = 3\varepsilon \le 1/2$ so that $\ell_\infty$ error at most $\varepsilon$ strictly identifies the active pair) — such that every learning algorithm which, for every $H \in \mathcal{F}$, learns the coefficients of $H$ to $\ell_\infty$ error at most $\varepsilon$ with probability at least $1 - \delta$ requires $\Omega\bigl(\frac{e^{2\beta}}{\beta^2\varepsilon^2}\log\frac{N}{\delta}\bigr)$ copies of $\rho_\beta$ (equivalently, any algorithm using fewer copies fails with probability greater than $\delta$ on at least one $H \in \mathcal{F}$). In the high-temperature regime this minimax lower bound matches (a) up to constants.

## Expansion

Identity terms are excluded because $e^{-\beta(H + cI)}$ normalizes to the same Gibbs state, so a coefficient of $I$ is not identifiable. For (a), at $\beta < \beta_c$ a cluster expansion of the log-partition function and of local marginals converges, and the marginals $\mathrm{tr}(E_a \rho_\beta)$ determine each $\lambda_a$ through an explicit, locally computable, Lipschitz inverse map; the log-partition function is $\Omega(\beta^2)$-strongly convex in this regime. The algorithm estimates local marginals from measurements of the copies, with concentration giving the $\log(n/\delta)/\varepsilon^2$ dependence and the $1/\beta^2$ factor coming from the sensitivity of the marginals to the coefficients. For (b), the $2N$ qubits are partitioned into $N$ disjoint pairs; each pair carries one of two commuting two-qubit Hamiltonians over $\{Z \otimes I, I \otimes Z, Z \otimes Z\}$ whose coefficient vectors differ by $\varepsilon' = 3\varepsilon \le 1/2$ in $\ell_\infty$, giving $N + 1$ product Gibbs states (one null and $N$ single-pair alternatives). Learning to $\ell_\infty$ error $\varepsilon < \varepsilon'/2$ uniquely identifies the underlying hypothesis in $\mathcal{F}$, so Fano's inequality for multiple hypothesis testing between product states gives the $\Omega(e^{2\beta}\log N / (\beta^2\varepsilon^2))$ bound at constant failure probability, and a block repetition/boosting reduction lifts it to failure probability $\delta \in (0, 1/3]$, yielding the $\log(N/\delta)$ factor.

Key unstated prerequisites needed before this node is ready for formalization:

- Cluster expansions for high-temperature Gibbs states of low-intersection Hamiltonians and their convergence radius.
- Estimation of local Pauli marginals from copies of a state with concentration bounds.
- Lower bounds for multiple hypothesis testing between product states.

## Depends on

- [Huang-Kueng-Preskill: classical shadows predict many properties from few measurements](../classical-shadows-and-shadow-tomography/classical-shadows-predict-many-observables.md)

## Proof depends on

- [Huang-Kueng-Preskill: classical shadows predict many properties from few measurements](../classical-shadows-and-shadow-tomography/classical-shadows-predict-many-observables.md)

## Sources

- J. Haah, R. Kothari and E. Tang, “Optimal learning of quantum Hamiltonians from high-temperature Gibbs states”, *2022 IEEE 63rd Annual Symposium on Foundations of Computer Science (FOCS)* (2022), 135–146, [doi:10.1109/focs54457.2022.00020](https://doi.org/10.1109/focs54457.2022.00020) (Theorem 1.1 for the algorithm, Theorem 1.2 with Theorem 5.3 for the $\ell_\infty$ lower bound with $\varepsilon \le 1/2$, Definition 2.1 and the problem statement in Section 1 excluding identity terms; numbering of the arXiv version [arXiv:2108.04842](https://arxiv.org/abs/2108.04842)).
