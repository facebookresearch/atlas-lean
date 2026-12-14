# Local-maximum complexity via Maïda's rate function

Restricting the deformed GOE determinant to the event that the matrix is negative semidefinite subtracts exactly Maïda's spiked top-eigenvalue rate $L(\theta, t)$ from the determinant's exponential rate. This is where the deformation amplitude $\theta$, invisible in the determinant alone, enters the complexity of local maxima.

Let $J_N := \theta\, e_1 e_1^\top + W_{N-1} - t\, I_{N-1}$ with $W_{N-1} \sim \mathrm{GOE}(N-1)$, let $\Phi_\star$ be the semicircle logarithmic potential, and let $L(\theta, t)$ be Maïda's rate function for the largest eigenvalue of a rank-one deformation of a GOE matrix.

**Proposition (uniform upper bound).** For every $U_0, T_0 > 0$ and all compact $U' \subset [-U_0, U_0]$, $T' \subset [-T_0, T_0]$, with $E' := U' \times T'$,

$$
\limsup_{N \to \infty} \ \sup_{(\theta, t) \in E'} \ \frac{1}{N} \log \mathbb{E}\bigl[|\det J_N|\, \mathbf{1}\{J_N \preceq 0\}\bigr] \ \le\ \sup_{(\theta, t) \in E'} \bigl[\Phi_\star(t) - L(\theta, t)\bigr].
$$

**Proposition (window lower bound).** For every $\delta > 0$ and every $(\theta_0, t_0)$, with $E_0^\delta$ the $\delta$-window around $(\theta_0, t_0)$,

$$
\liminf_{N \to \infty} \frac{1}{N} \log \int_{(\theta, t) \in E_0^\delta} \mathbb{E}\bigl[|\det J_N|\, \mathbf{1}\{J_N \preceq 0\}\bigr]\, d\theta\, dt \ \ge\ \Phi_\star(t_0) - L(\theta_0, t_0).
$$

Since $J_N \preceq 0$ says exactly that $\lambda_{\max}(\theta e_1 e_1^\top + W_{N-1}) \le t$, the constraint costs $e^{-N L(\theta, t) + o(N)}$, and the determinant on that event still contributes $\Phi_\star(t)$: the two rates add. Because $L(\theta, t) = \infty$ for $t < 2$ and $L(\theta, t) = 0$ outside the spiked window, local maxima are suppressed exactly where the shift falls below the bulk edge, and the subtraction is inert where the deformation is too weak to pull an eigenvalue out of the bulk.

This is the one place in the argument where the signal strength changes the exponential order of the count of local maxima rather than of critical points, and it is what separates $S_0$ from $S_\star$.

## Depends on

- [Exponential asymptotics of the deformed GOE determinant](deformed-goe-determinant-asymptotics.md): the unconstrained rate $\Phi_\star(t)$ and the matrix $J_N$
- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): Maïda's rate function $L(\theta, t)$ and the negative-definiteness characterization of a local maximum

## Proof depends on

- [Exponential asymptotics of the deformed GOE determinant](deformed-goe-determinant-asymptotics.md): the determinant bounds the constrained ones are built from
- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): the large deviation principle for the largest eigenvalue of the spiked ensemble

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, the proof of Theorem 2 and parts (b) and (c) of its key proposition, [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
- M. Maïda, "Large deviations for the largest eigenvalue of rank one deformations of Gaussian ensembles", *Electronic Journal of Probability* 12 (2007), 1131–1150, Theorem 2.1, [doi:10.1214/EJP.v12-438](https://doi.org/10.1214/EJP.v12-438).
