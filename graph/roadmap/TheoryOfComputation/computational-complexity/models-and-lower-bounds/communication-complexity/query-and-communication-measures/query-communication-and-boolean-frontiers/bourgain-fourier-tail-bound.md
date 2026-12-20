# Bourgain's Fourier tail bound for low-influence Boolean functions

Every Boolean function $f : \{-1, 1\}^n \to \{-1, 1\}$ whose degree-$\le k$ influences are all at most $\operatorname{Var}[f]^5 C^{-k}$ has Fourier tail weight $\mathbf{W}^{> k}[f] = \Omega(\operatorname{Var}[f] / \sqrt{k})$.

## Statement

There is a universal constant $C > 0$ such that for every integer $k \ge 2$ and every Boolean function $f : \{-1, 1\}^n \to \{-1, 1\}$, writing $\mathrm{Inf}_i^{\le k}[f] = \sum_{S \ni i, |S| \le k} \widehat{f}(S)^2$ and $\mathrm{Inf}_i^{(\rho)}[f] = \sum_{S \ni i} \rho^{|S| - 1} \widehat{f}(S)^2$:

1. (Kindler–O'Donnell, Theorem 3.2) If $\mathrm{Inf}_i^{\le k}[f] \le \operatorname{Var}[f]^5 C^{-k}$ for all $i \in [n]$, then $\mathbf{W}^{> k}[f] = \sum_{|S| > k} \widehat{f}(S)^2 \ge \Omega(\operatorname{Var}[f]) / \sqrt{k}$.
2. (Kindler–O'Donnell, Theorem 3.19) If $\mathrm{Inf}_i^{(1 - 1/(Ck))}[f] \le \kappa \le 1/2$ for all $i \in [n]$, then

$$
\mathbf{W}^{> k}[f] \ge \frac{\operatorname{Var}[f] - \kappa^{1/(Ck)}}{C \sqrt{k} \log^{1.5} k}.
$$

Bourgain's original theorem, as Kindler and O'Donnell quote it, gives a lower bound $k^{-1/2 - o(1)}$ under a low-influence hypothesis.

## Expansion

Decompose the Bourgain / Kindler–O'Donnell proof into four lemmas:

1. *Low-degree influence regularity*: express the hypotheses $\mathrm{Inf}_i^{\le k}[f] \le \operatorname{Var}[f]^5 C^{-k}$ (item 1) and $\mathrm{Inf}_i^{(1 - 1/(Ck))}[f] \le \kappa \le 1/2$ (item 2) as small coordinatewise variance contributions in the degree-$\le k$ truncation $f^{\le k}$.
2. *Elementary noise-sensitivity lower bound*: prove that any Boolean function with $\sum_i \widehat{f}(i)^2 = \Omega(1)$ and small individual level-$1$ weights has noise sensitivity $\mathrm{NS}_\delta(f) = \Omega(\sqrt{\delta} / \sqrt{\ln(1/\delta)})$.
3. *From noise sensitivity to Fourier tails*: translate the noise-sensitivity lower bound at $\delta = 1/k$ into the lower bounds on $\mathbf{W}^{> k}[f]$ of items 1 and 2.
4. *Gaussian rotation sensitivity and invariance*: combine Gaussian Hermite tail bounds with the Mossel–O'Donnell–Oleszkiewicz invariance principle to sharpen the Boolean tail bound to the optimal $\Omega(k^{-1/2})$.

## Depends on

- [Fourier–Walsh coefficient under the uniform measure](../../../../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)

## Proof depends on

- [Fourier–Walsh coefficient under the uniform measure](../../../../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-fourier-coeff.md)
- [Hypercontractivity Theorem (Bonami–Beckner)](../../../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)
- [Majority Is Stablest](../../../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/majority-is-stablest.md)
- [Talagrand's variance inequality on the Boolean cube](talagrand-variance-inequality-boolean-cube.md)

## Background

- [Friedgut's Junta Theorem](../../../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/friedgut-junta-theorem.md): Friedgut's junta theorem characterizes functions with bounded total influence.
- [KKL inequality with constant $2$ at $p = 1/2$](../../../../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/a-damped-kkl-inequality-under-p-biased-measures/fpe-kkl-gain-at-half.md): KKL guarantees a high-influence variable for balanced Boolean functions.

## Sources

- J. Bourgain, "On the distribution of the Fourier spectrum of Boolean functions", *Israel Journal of Mathematics* 131(1):269–276, 2002, [https://doi.org/10.1007/BF02785861](https://doi.org/10.1007/BF02785861).
- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC)*, pp. 137–147, 2012, Theorem 3.2 and Theorem 3.19, [https://doi.org/10.1109/CCC.2012.35](https://doi.org/10.1109/CCC.2012.35).
