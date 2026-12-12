# Lévy–Itô decomposition

Let $X$ be a [Lévy process](spectrally-negative-levy-processes/levy-process.md). Then there are $\gamma \in \mathbb R$, $\sigma \in \mathbb R$ and a measure $\nu$ on $\mathbb R \setminus \{0\}$ with $\int \min(1, y^2)\, \nu(dy) < \infty$ such that the jumps of $X$, $N_t = \sum_{s \le t,\ \Delta X_s \ne 0} \delta_{\Delta X_s}$, form a [Poisson point process](poisson-point-process-with-sigma-finite-intensity.md) of intensity $\nu$, there is a Brownian motion $B$ (Mathlib's [`IsBrownianReal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/BrownianMotion/Basic.lean#L301)) independent of $N$, and, almost surely, for all $t \ge 0$,

$$X_t = \sigma B_t + \gamma t + \int_{\{|y| > 1\}} y\, N_t(dy) + \int_{\{|y| \le 1\}} y\, \tilde N_t(dy).$$

The last term is the limit as $\varepsilon \downarrow 0$, in $L^2$ uniformly for $t$ in bounded intervals, of the [compensated integrals](compensated-integrals-against-a-poisson-point-process.md)

$$\int_{\{\varepsilon < |y| \le 1\}} y\, \bigl(N_t(dy) - t\,\nu(dy)\bigr).$$

Moreover, for all $p \in \mathbb R$ and $t \ge 0$,

$$E\bigl[e^{ipX_t}\bigr] = \exp\Bigl(t\Bigl(i\gamma p - \frac{\sigma^2 p^2}{2} + \int \bigl(e^{ipy} - 1 - ipy\,\mathbf 1_{\{|y| \le 1\}}\bigr)\, \nu(dy)\Bigr)\Bigr).$$

## Depends on

- [Lévy process](spectrally-negative-levy-processes/levy-process.md): $X$.
- [Poisson point process with σ-finite intensity](poisson-point-process-with-sigma-finite-intensity.md): $N$.
- [Compensated integrals against a Poisson point process](compensated-integrals-against-a-poisson-point-process.md): the compensated integrals.

## Proof depends on

- [Lévy–Itô path decomposition](levy-processes-and-functional-limits/levy-ito-path-decomposition.md): general $\mathbb R^d$ decomposition.

## Sources

- A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of November 1, 2019, <https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf>, Section 2.3, the construction (2.28) and the characteristic exponent (2.29), Theorem 2.12, (2.23) (the limit of the compensated small-jump integrals), and Theorem 2.14 (both parts; here in dimension one, with drift $b = \gamma$ and $a = \sigma^2$).
