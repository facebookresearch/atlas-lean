# Spiked tensor complexity functions and their large deviation bounds

The expected numbers of critical points and of local maxima of the spiked Gaussian $p$-tensor landscape satisfy matching large deviation upper and lower bounds at speed $N$, with rates the complexity functions $S_\star$ and $S_0 = S_\star - L$.

Let $p \ge 3$ and $\lambda > 0$ be fixed. Define, on $[-1, 1] \times \mathbb{R}$,

$$
S_\star(m, x) := \tfrac{1}{2}\bigl(\log(p - 1) + 1\bigr) + \tfrac{1}{2}\log(1 - m^2) - p \lambda^2 m^{2p-2}(1 - m^2) - (x - \lambda m^p)^2 + \Phi_\star\Bigl(\sqrt{\tfrac{2p}{p-1}}\, x\Bigr),
$$

$$
S_0(m, x) := S_\star(m, x) - L\bigl(\theta(m), t(x)\bigr),
$$

where

$$
\Phi_\star(t) := \begin{cases}
\dfrac{t^2}{4} - \dfrac{1}{2}, & |t| \le 2, \\[8pt]
\dfrac{t^2}{4} - \dfrac{1}{2} - \dfrac{|t|}{4}\sqrt{t^2 - 4} + \log\Bigl(\sqrt{\dfrac{t^2}{4} - 1} + \dfrac{|t|}{2}\Bigr), & |t| > 2,
\end{cases}
$$

the logarithmic potential $\Phi_\star(t) = \int \log|y - t|\, \sigma_{sc}(dy)$ of the semicircle law on $[-2, 2]$;
$L$ is the source's rate for the event $\lambda_{\max} \le t$, from [the conditional Hessian page](spiked-hessian-rank-one-goe-perturbation.md), Maïda's rate rescaled to semicircle support $[-2, 2]$ (footnote 2, p. 2298), $\theta(m) = \sqrt{2p(p-1)}\,\lambda m^{p-2}(1 - m^2)$ and $t(x) = \sqrt{2p/(p-1)}\, x$. Both $S_\star$ and $S_0$ take values in $[-\infty, \infty)$: the term $\tfrac{1}{2}\log(1 - m^2)$ is $-\infty$ at $m = \pm 1$, and $L = \infty$ below the bulk edge.

**Theorem (Ben Arous–Mei–Montanari–Nica).** For all Borel sets $M \subset [-1, 1]$ and $E \subset \mathbb{R}$,

$$
\limsup_{N \to \infty} \Bigl\{\frac{1}{N}\log \mathbb{E}\bigl[\operatorname{Crt}_{N,\star}(M, E)\bigr] - \sup_{m \in \overline{M},\, x \in \overline{E}} S_\star(m, x)\Bigr\} \le 0,
$$

$$
\liminf_{N \to \infty} \Bigl\{\frac{1}{N}\log \mathbb{E}\bigl[\operatorname{Crt}_{N,\star}(M, E)\bigr] - \sup_{m \in M^\circ,\, x \in E^\circ} S_\star(m, x)\Bigr\} \ge 0,
$$

and the same two bounds hold with $\operatorname{Crt}_{N,0}$ in place of $\operatorname{Crt}_{N,\star}$ and $S_0$ in place of $S_\star$.

## Depends on

- [Spiked Gaussian tensor model and maximum-likelihood landscape](spiked-tensor-model-and-mle-landscape.md): the counters $\operatorname{Crt}_{N,\star}, \operatorname{Crt}_{N,0}$
- [Semicircle distribution](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/semicircle-law.md): the semicircle law $\sigma_{sc}$ on $[-2, 2]$
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): the potential $\Omega$ of the semicircle on $[-\sqrt{2}, \sqrt{2}]$, with $\Phi_\star(t) = \Omega(t/\sqrt{2}) + \tfrac{1}{2}\log 2$
- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): the rate $L$ in the source's normalization, and the parameters $\theta(m), t(x)$

## Proof depends on

- [Latitude-sliced Kac–Rice integral for the spiked tensor landscape](latitude-sliced-kac-rice-for-spiked-tensor.md): the two-dimensional integral and its exponential factor
- [Exponential asymptotics of the deformed GOE determinant](deformed-goe-determinant-asymptotics.md): the determinant's rate $\Phi_\star(t)$, for the critical-point count
- [Local-maximum complexity via Maïda's rate function](local-maximum-complexity-via-maida-rate.md): the constrained rate $\Phi_\star(t) - L(\theta, t)$, for the local-maximum count

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, Theorem 2.1 (p. 2287) and Theorem 2.2 (p. 2288), with $S_\star$, $\Phi_\star$, $S_0$ and $L$ as in (2.2)–(2.9), [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
