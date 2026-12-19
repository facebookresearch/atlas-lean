# Azuma–Hoeffding inequality for conditionally sub-Gaussian increments

Let $\Omega$ be a standard Borel space with a measure $\mu$ that is a probability measure or the zero measure, let
$(\mathcal F_i)_{i \in \mathbb N}$ be a filtration on $\Omega$, let $Y_0, Y_1, \dots \colon \Omega \to \mathbb R$ be
adapted to it, each $Y_i$ strongly $\mathcal F_i$-measurable, and let $c_0, c_1, \dots \ge 0$ and $n$ be a natural
number. Suppose that $Y_0$ has a [sub-Gaussian moment-generating function](has-subgaussian-mgf.md) with parameter
$c_0$ with respect to $\mu$, and that for every $i$ with $i + 1 < n$, $Y_{i+1}$ is conditionally sub-Gaussian given
$\mathcal F_i$ with parameter $c_{i+1}$: for every real $s$, $e^{s Y_{i+1}}$ is integrable and
$\mathbb E[e^{s Y_{i+1}} \mid \mathcal F_i] \le e^{c_{i+1} s^2 / 2}$ almost surely. Then, for every
$\varepsilon \ge 0$,

$$
\mu\Big(\Big\{\omega : \varepsilon \le \sum_{i=0}^{n-1} Y_i(\omega)\Big\}\Big)
  \le \exp\Big(-\frac{\varepsilon^2}{2 \sum_{i=0}^{n-1} c_i}\Big),
$$

where the quotient is read as $0$ when $\sum_{i=0}^{n-1} c_i = 0$, so that the bound is then $1$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the theorem: [`ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/SubGaussian.lean#L914 "ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF"), with the conditional sub-Gaussian moment-generating function [`ProbabilityTheory.HasCondSubgaussianMGF`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/SubGaussian.lean#L540 "ProbabilityTheory.HasCondSubgaussianMGF").
