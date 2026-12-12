# Operator threshold gap on labelled bond graphs

Let $G$ be an infinite, connected, locally finite, quasi-transitive [labelled bond graph](labelled-independent-bond-law.md) with positive vertex expansion. Use the critical parameter $p_c$ for existence of an infinite cluster with positive probability, the operator threshold $p_2$ (the supremum of the parameters admitting a bounded realization of the two-point matrix on complex $\ell^2(V)$), and $p_u$ (the infimum of the parameters with exactly one infinite cluster almost surely). Then

$$
p_c<p_2\le p_u.
$$

The first inequality is strict; the result does not assert a strict inequality between $p_2$ and $p_u$.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md).
- [Critical threshold](independent-bond-percolation-with-edge-labels/pc.md).
- [Two-point operator threshold](independent-bond-percolation-with-edge-labels/p.md).
- [Uniqueness threshold](independent-bond-percolation-with-edge-labels/pu.md).

## Proof depends on

- [Critical two-point norm on labelled bond graphs](critical-two-point-norm-on-labelled-bond-graphs.md), for bounded realization at the critical parameter.

## Proof

The checked proof obtains a bounded realization of the critical two-point matrix and uses `mainConclusion_of_critical_bounded` to assemble the general-graph conclusion. The two threshold comparisons are the next two clauses after the critical norm identity and finiteness. The strict gap is a clause of the checked result, not an inference that mere membership of $p_c$ in the boundedness set makes its supremum strictly larger.

## Sources

- OpenAI, [`OAI.Percolation.BenjaminiSchramm.full_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/Main.lean#L9-L12), [assembly from critical boundedness](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/OperatorGap.lean#L44-L53), and the [threshold clauses](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L81-L88). See the [BenjaminiSchramm certificate](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L801-L837), which records the Comparator check with the usual three axioms (October 10, 2026).
