# Local-maximum complexity via Maïda's rate function

Restricting the deformed GOE determinant to the event that the matrix is negative semidefinite subtracts exactly Maïda's spiked top-eigenvalue rate $L(\theta, t)$ from the determinant's exponential rate. This is where the deformation amplitude $\theta$, invisible in the determinant alone, enters the complexity of local maxima.

Let $J_N := \theta\, e_1 e_1^\top + W_{N-1} - t\, I_{N-1}$, where $W_{N-1} \sim \mathrm{GOE}(N-1)$ is normalized with off-diagonal variance $1/(N-1)$ and diagonal variance $2/(N-1)$, so that its limiting spectral measure is the semicircle law on $[-2, 2]$. Let $\Phi_\star$ be the semicircle logarithmic potential of [the determinant page](deformed-goe-determinant-asymptotics.md), and let $L(\theta, t)$ be the source's rate for the event $\lambda_{\max}(\theta e_1 e_1^\top + W_{N-1}) \le t$, from [the conditional Hessian page](spiked-hessian-rank-one-goe-perturbation.md): Maïda's large deviation rate rescaled to semicircle support $[-2, 2]$ (the source's footnote 2, p. 2298), which is not the normalization of Maïda's own paper.

**Proposition (uniform upper bound).** For every $U_0, T_0 > 0$ and all compact $U' \subset [-U_0, U_0]$, $T' \subset [-T_0, T_0]$, with $E' := U' \times T'$,

$$
\limsup_{N \to \infty} \ \sup_{(\theta, t) \in E'} \ \frac{1}{N} \log \mathbb{E}\bigl[|\det J_N|\, \mathbf{1}\{J_N \preceq 0\}\bigr] \ \le\ \sup_{(\theta, t) \in E'} \bigl[\Phi_\star(t) - L(\theta, t)\bigr].
$$

**Proposition (window lower bound).** For every $\delta > 0$ and every $(\theta_0, t_0)$, with $E_0^\delta$ the $\delta$-window around $(\theta_0, t_0)$,

$$
\liminf_{N \to \infty} \frac{1}{N} \log \int_{(\theta, t) \in E_0^\delta} \mathbb{E}\bigl[|\det J_N|\, \mathbf{1}\{J_N \preceq 0\}\bigr]\, d\theta\, dt \ \ge\ \Phi_\star(t_0) - L(\theta_0, t_0).
$$

## Depends on

- [Exponential asymptotics of the deformed GOE determinant](deformed-goe-determinant-asymptotics.md): the unconstrained rate $\Phi_\star(t)$ and the matrix $J_N$
- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): the rate function $L(\theta, t)$ in the source's normalization, and the negative-definiteness characterization of a local maximum

## Proof depends on

- [Exponential asymptotics of the deformed GOE determinant](deformed-goe-determinant-asymptotics.md): the determinant bounds the constrained ones are built from
- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): the large deviation principle for the largest eigenvalue of the spiked ensemble
- [Ben Arous–Guionnet large deviation principle](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): the empirical spectral measure's large deviation principle, which the determinant estimate under the constraint rests on

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, Proposition 4.11(b) and (c) (§4.6, pp. 2316–2317), [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
- M. Maïda, "Large deviations for the largest eigenvalue of rank one deformations of Gaussian ensembles", *Electronic Journal of Probability* 12 (2007), 1131–1150, [doi:10.1214/EJP.v12-438](https://doi.org/10.1214/EJP.v12-438); the large deviation principle is its Theorem 1.1, stated precisely as its Theorem 3.2, as read in the author's revised version [arXiv:math/0609738v2](https://arxiv.org/abs/math/0609738v2) (2019), which corrects a typo in the rate function of Theorem 3.2; the published edition was not read.
