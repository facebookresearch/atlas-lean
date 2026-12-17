# Coupled nonuniqueness interval on labelled bond graphs

Let $G$ be an infinite, connected, locally finite, quasi-transitive [labelled bond graph](labelled-independent-bond-law.md) with positive vertex expansion, and let $p_c$ be its critical parameter. Assign every bond label $e$ an independent uniform random variable $U_e$ on $[0,1]$. At parameter $p$ retain the labels $e$ with $U_e\le p$. There exist $a,b$ with $p_c<a<b<1$ such that, for almost every draw of the entire family $(U_e)_e$, the retained configuration has infinitely many distinct infinite clusters for **every** $p\in[a,b]$.

The full closed interval is on one probability-one event in the common-label law, including its endpoints. The endpoint $b$ is not defined to be the two-point operator threshold. This result does not assert simultaneous nonuniqueness throughout $(p_c,p_u)$.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md).
- [Critical threshold](independent-bond-percolation-with-edge-labels/pc.md).
- [Uniform labels for all bonds](independent-bond-percolation-with-edge-labels/uniform-label-law.md).
- [Retained labels](independent-bond-percolation-with-edge-labels/retained-labels.md).
- [Set of infinite clusters](independent-bond-percolation-with-edge-labels/infinite-clusters.md).
- [Bond graph](independent-bond-percolation-with-edge-labels/bond-graph.md).
- [Locally finite](independent-bond-percolation-with-edge-labels/locally-finite.md).
- [Quasi-transitive](independent-bond-percolation-with-edge-labels/quasi-transitive.md).
- [Vertex expansion](independent-bond-percolation-with-edge-labels/vertex-expansion.md).

## Proof depends on

- [Operator threshold gap on labelled bond graphs](operator-threshold-gap-on-labelled-bond-graphs.md), for a parameter above $p_c$ with a bounded realization.

## Proof

The checked proof uses the strict gap $p_c<p_2$ to choose a parameter $q$ with a bounded realization and a parameter $p$ with $p_c<p<q$, and applies its interval lemma, which concludes for every parameter in $[p,q]$ at once. The last clause of `MainConclusion` places the almost-everywhere quantifier over the independent product labels outside the universal quantifier over the interval. That is the desired single event. Separate probability-one statements for individual $p$ are not a substitute for the coupling conclusion.

## Expansion

- Add pages, each with its source, for the covering argument under the common labels (finitely many infinite clusters at some parameter of the interval force a covering event), the survival estimate that excludes such a covering together with an infinite cluster at the lower endpoint, and the almost sure existence of an infinite cluster at a parameter above $p_c$.

## Sources

- OpenAI, [`OAI.Percolation.BenjaminiSchramm.full_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/Main.lean#L9-L12), [assembly from critical boundedness](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/OperatorGap.lean#L44-L53), and the [product labels and final interval clause](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L75-L88). See the [BenjaminiSchramm certificate](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L801-L837) for the exact checked theorem and allowed axioms (October 10, 2026).
- OpenAI, [`coupled_interval`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/UnimodularPercolation/Clusters/Uniqueness.lean#L574-L593), whose hypotheses are a parameter above $p_c$ and a parameter at which a bounded realization exists.
