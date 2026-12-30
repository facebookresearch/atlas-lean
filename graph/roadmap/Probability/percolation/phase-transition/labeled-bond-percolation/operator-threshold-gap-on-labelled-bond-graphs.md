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
- [Bond graph](independent-bond-percolation-with-edge-labels/bond-graph.md).
- [Locally finite](independent-bond-percolation-with-edge-labels/locally-finite.md).
- [Quasi-transitive](independent-bond-percolation-with-edge-labels/quasi-transitive.md).
- [Vertex expansion](independent-bond-percolation-with-edge-labels/vertex-expansion.md).

## Proof depends on

- [Critical two-point norm on labelled bond graphs](critical-two-point-norm-on-labelled-bond-graphs.md), for bounded realization at the critical parameter.
- [Uniqueness of the infinite cluster excludes a bounded two-point operator](uniqueness-excludes-a-bounded-two-point-operator.md), for the inequality $p_2\le p_u$.

## Expansion

- Add pages, each with its source, for the inputs of the proof that no page states: right-openness of bounded realizability (for a graph of bounded degree, a bounded realization at a parameter in $(0,1)$ gives one at a larger parameter), together with $0<p_c<1$. The inequality $p_2\le p_u$ is on [its own page](uniqueness-excludes-a-bounded-two-point-operator.md).

## Sources

- OpenAI, [`OAI.Percolation.BenjaminiSchramm.full_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/Main.lean#L9-L12), [assembly from critical boundedness](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/OperatorGap.lean#L44-L53), and the [threshold clauses](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L81-L88). See the [BenjaminiSchramm certificate](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L801-L837), which records the Comparator check with the usual three axioms (October 10, 2026).
- OpenAI, [`operatorBounded_open_right`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/UnimodularPercolation/Kernel/Sprinkling.lean#L786-L819) and [`mainConclusion_of_critical_bounded`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/UnimodularPercolation/Kernel/Sprinkling.lean#L821-L835), for the openness step and the assembly of the strict gap from critical boundedness.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision fd4aeeb2), which we have not read; we have not checked the statement against a source.
