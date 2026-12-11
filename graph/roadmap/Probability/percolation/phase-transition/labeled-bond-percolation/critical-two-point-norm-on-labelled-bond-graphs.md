# Critical two-point norm on labelled bond graphs

Let $G$ be a [labelled bond graph](labelled-independent-bond-law.md) with infinitely many vertices. Suppose it is connected, locally finite, and quasi-transitive, and has positive vertex expansion. Local finiteness counts incident labels and quasi-transitivity uses automorphisms that preserve the endpoints of labels. The vertex expansion is the infimum of $|\partial_V A|/|A|$ over nonempty finite vertex sets $A$, with $\partial_V A$ consisting of neighbors outside $A$.

For $p\in[0,1]$, let $\tau_p(x,y)$ be the connection probability under independent bond retention at parameter $p$. Let $N(p)$ be the infimum of the norms of bounded operators on complex $\ell^2(V)$ with matrix $\tau_p$, with $N(p)=+\infty$ if there is no such operator. Let $p_c$ be the infimum of parameters at which there is a positive probability of some infinite cluster. Then

$$
\sup_{0\le p<p_c} N(p)=N(p_c)<+\infty.
$$

In particular the two-point matrix is realized by a bounded operator at $p_c$. The supremum on the left ranges strictly below $p_c$.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md).
- [Critical threshold](independent-bond-percolation-with-edge-labels/pc.md).
- [Two-point connection probability](independent-bond-percolation-with-edge-labels/two-point.md).
- [Operator norm of the two-point kernel](independent-bond-percolation-with-edge-labels/operator-norm.md).

## Proof

The checked proof first obtains the critical boundedness of the labelled graph by passing to its subdivision and transferring the bound back. In the subdivision the proof separates the unimodular case from the case in which a strict threshold gap gives boundedness at criticality. The release proves the required subdivision gap rather than assuming it. The first two clauses of its `MainConclusion` give the equality with the supremum and finiteness, respectively. Finiteness excludes the empty set of realizing operators by the norm convention.

## Sources

- OpenAI, [`OAI.Percolation.BenjaminiSchramm.full_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/Main.lean#L9-L12), with the [critical boundedness proof route](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/OperatorGap.lean#L12-L53) and the [first two clauses of the comparator conclusion](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L81-L88). The source theorem and exact statement were checked with Comparator, permitting only `propext`, `Quot.sound` and `Classical.choice`; see the [BenjaminiSchramm certificate](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L801-L837) (October 10, 2026).
