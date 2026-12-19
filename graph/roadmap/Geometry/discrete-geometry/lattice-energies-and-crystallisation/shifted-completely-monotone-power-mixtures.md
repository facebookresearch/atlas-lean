# Positive shifts of completely monotone functions as power mixtures

Let $g:\mathbb R\to\mathbb R$ be smooth on $(0,\infty)$ with $(-1)^r g^{(r)}(s)\ge0$ for every integer $r\ge0$ and all $s>0$. Fix $\varepsilon>0$. There exists a finite nonnegative Borel measure $\rho$ on $[0,1]$ such that

$$
\rho([0,1])=g(\varepsilon),\qquad
 g(\varepsilon+t)=\int_{[0,1]}v^t\,d\rho(v)\quad\text{for every }t>0.
$$

At positive $t$, the integrand is zero at $v=0$ and one at $v=1$. The integral identity does not include $t=0$. Finiteness is asserted for the shifted representation at each positive $\varepsilon$, not for a measure representing the original unshifted function.

## Depends on

- [Complete monotonicity on positive arguments](aimgeometry-problem81/is-completely-monotone.md).

The integration variable ranges over the closed interval, including both endpoints.

## Proof depends on

The alternating differences of the samples $g(\varepsilon+jd)$ are nonnegative for step $d>0$ and integers $j\ge0$. The [Hausdorff positivity criterion](../../../Analysis/harmonic-analysis/integral-transforms/hausdorff-moment-problem/hausdorff-positivity.md) in one dimension gives the finite-measure moment representation for such samples. The moment-to-power passage uses continuous tests $v\mapsto v^t$ with $t>0$ and weak convergence on the compact interval.

## Sources

- OpenAI, [`OAI.TriangularUniversal.PositiveMixture.CM.shifted_mixture`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Mixtures.lean#L889-L898), with [`CM` and the derivative condition](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Mixtures.lean#L718-L720). The lemma enters the [checked universal energy proof](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json) through the [mixture of shifted energies](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/Triangular/Energy/Mixtures.lean#L984-L992).
