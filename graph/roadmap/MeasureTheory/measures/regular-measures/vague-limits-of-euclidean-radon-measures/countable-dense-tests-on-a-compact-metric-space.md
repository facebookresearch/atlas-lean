# Countable dense tests on a compact metric space

Let $(K,d)$ be a compact metric space. The space $C(K,\mathbb R)$ of real continuous functions on $K$ is separable in the uniform norm. That is, there is a countable family $D\subseteq C(K,\mathbb R)$ such that for every $f\in C(K,\mathbb R)$ and every $\varepsilon>0$ there is a $g\in D$ with

$$
\|f-g\|_\infty=\sup_{x\in K}|f(x)-g(x)|<\varepsilon.
$$

On the empty space the uniform norm is zero.

## Depends on

- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): use finite covers by balls at each positive scale.
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md): use normalized distances to the complements of smaller balls still covering the space, with closures inside the original balls. For a ball equal to the whole space use the constant weight one instead of distance to the empty set.

## Sources

- Changyu Guo, notes on *Introduction to Geometric Measure Theory*, University of Fribourg, 26 December 2018, [§2.7, Theorem 2.52 and proof, pp. 24–25](https://homeweb.unifr.ch/wengerst/pub/GMT2019/IntroGMT.pdf#page=24), separability assertion.
- Mathlib, [`ContinuousMap.instSeparableSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/SecondCountableSpace.lean#L110-L112) for the compact-open topology on maps from a locally compact second-countable space to a second-countable space; [`ContinuousMap.tendsto_iff_tendstoUniformly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/CompactConvergence.lean#L333-L338) for uniform convergence on a compact domain.
