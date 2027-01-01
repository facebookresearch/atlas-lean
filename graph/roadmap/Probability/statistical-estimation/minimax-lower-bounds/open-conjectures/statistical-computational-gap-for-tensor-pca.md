# Statistical-computational gap for tensor PCA

In the spiked tensor model $Y = \beta v^{\otimes p} + W$ with $p \ge 3$, a unit vector $v$ and Gaussian noise $W$, estimating $v$ is information-theoretically possible once $\beta \gtrsim \sqrt{n}$, while known polynomial-time algorithms need $\beta \gtrsim n^{p/4}$. Is it true that no polynomial-time algorithm succeeds when $\beta \le n^{p/4 - \varepsilon}$?

Fix an integer $p \ge 3$. For $n \ge 1$ and $\beta = \beta(n) > 0$, observe

$$
Y = \beta\, v^{\otimes p} + W \in (\mathbb{R}^n)^{\otimes p},
$$

where $v$ is uniform on the unit sphere $S^{n-1}$ and $W$ has independent standard Gaussian entries, independent of $v$. Write $\mathbb{P}_\beta$ for the law of $Y$ and $\mathbb{Q}$ for the law of $W$ alone.

**Model of computation.** Algorithms are deterministic or randomized machines in the bit model. They receive every entry of the input tensor rounded to the nearest multiple of $n^{-K}$ and clipped to $[-n^{K}, n^{K}]$, for a fixed integer $K \ge 1$, so each entry has $O(\log n)$ bits and the input has $O(n^p \log n)$ bits; *polynomial time* means time $n^{O(1)}$ on this input. Rounding at this precision moves each entry by at most $n^{-K}$, and clipping is negligible in the conjectured range $\beta \le n^{p/4}$, where it alters the input only on an event of probability tending to $0$, though not for arbitrary $\beta > 0$; this is a standard finite-precision convention for problems with Gaussian inputs.

An estimator $\hat v = \hat v(Y) \in S^{n-1}$ achieves *weak recovery* if there is a constant $c > 0$ with $\Pr\left[\lvert\langle \hat v, v\rangle\rvert \ge c\right] \ge c$ for all large $n$.

**Known thresholds.** There are constants $0 < c_p < C_p$ such that weak recovery is information-theoretically achievable (by maximum likelihood) when $\beta \ge C_p\sqrt{n}$ and impossible when $\beta \le c_p\sqrt{n}$. Spectral methods on tensor unfoldings and sum-of-squares relaxations achieve weak recovery in polynomial time when $\beta \ge n^{p/4}$ times a polylogarithmic factor in $n$.

The two formulations below are separate conjectures; neither is asserted here to imply the other.

**Conjecture A (recovery).** For every fixed $\varepsilon > 0$, no polynomial-time algorithm in the model above achieves weak recovery when $\beta \le n^{p/4 - \varepsilon}$.

**Conjecture B (detection).** For every fixed $\varepsilon > 0$ and every polynomial-time test $T$ in the model above with output in $\{0, 1\}$, if $\beta \le n^{p/4 - \varepsilon}$ then

$$
\mathbb{Q}(T = 1) + \mathbb{P}_\beta(T = 0) \not\to 0 \quad (n \to \infty),
$$

that is, no polynomial-time test distinguishes $\mathbb{P}_\beta$ from $\mathbb{Q}$ with both error probabilities tending to $0$.

## Depends on

None.

## Proof depends on

None.

## What would settle it

A polynomial-time algorithm achieving weak recovery at $\beta = n^{p/4 - \varepsilon}$ for some $\varepsilon > 0$ refutes Conjecture A, and a polynomial-time test with vanishing error probabilities at such $\beta$ refutes Conjecture B. Establishing it for all polynomial-time algorithms is out of reach of current techniques without assumptions; an average-case reduction from a standard hardness hypothesis gives conditional evidence, as the [secret-leakage planted clique reductions](../statistical-query-lower-bounds-for-planted-problems/secret-leakage-planted-clique-reductions.md) do under a hypergraph planted clique conjecture. Lower bounds for restricted algorithm classes, such as [low-degree polynomials](../low-degree-likelihood-ratio-method/tensor-pca-low-degree-hardness.md) or sum-of-squares, support but do not settle it.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Richard and Montanari introduced the model and identified the gap between $\sqrt{n}$ and $n^{p/4}$. For tensors of order three, Hopkins, Shi and Steurer gave sum-of-squares algorithms at the $n^{3/4}$ scale up to logarithmic factors and degree-four sum-of-squares lower bounds. Kunisky, Wein and Bandeira show [low-degree hardness](../low-degree-likelihood-ratio-method/tensor-pca-low-degree-hardness.md) below $n^{p/4}$ for a Rademacher spike, uniform on $\{\pm 1\}^n$ up to scaling, not for the spherical prior used here, and Brennan and Bresler reduce from a hypergraph planted clique conjecture.

## Sources

- E. Richard and A. Montanari, "A statistical model for tensor PCA", NeurIPS (2014); arXiv:1411.1076v1.
- S. B. Hopkins, J. Shi and D. Steurer, "Tensor principal component analysis via sum-of-squares proofs", COLT (2015); arXiv:1507.03269v1.
- D. Kunisky, A. S. Wein and A. S. Bandeira, "Notes on computational hardness of hypothesis testing: predictions using the low-degree likelihood ratio", arXiv:1907.11636.
- M. Brennan and G. Bresler, "Reducibility and statistical-computational gaps from secret leakage", COLT (2020), arXiv:2005.08099.
