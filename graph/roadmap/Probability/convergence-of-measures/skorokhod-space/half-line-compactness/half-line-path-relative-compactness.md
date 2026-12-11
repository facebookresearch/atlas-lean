# Relative compactness of Euclidean-valued path families on the half-line

Let $d\ge1$ be an integer and give $D^d=D([0,\infty),\mathbb R^d)$ the local $J_1$ topology. Write $|\cdot|$ for the maximum norm and $\|x\|_S=\sup_{0\le t\le S}|x(t)|$. For $A\subseteq D^d$, its closure is compact if and only if for every $S>0$ both conditions hold:

1. $\sup_{x\in A}\|x\|_S<\infty$.
2. $\lim_{\delta\downarrow0}\sup_{x\in A}w'(x,\delta,S)=0$.

In condition 1 one may instead require that $\sup_{x\in A}|x(t)|<\infty$ for each rational $t\in[0,S]$. Suprema here are of nonnegative quantities, with value zero for the empty family. Condition 2 uses the [half-open half-line modulus](half-line-oscillation-modulus.md), not the [endpoint-aware modulus](../endpoint-aware-modulus-w-t-of-finite-valued-cadl.md) whose last interval is closed at a prescribed terminal time.

## Depends on

- [Local Skorokhod J1 topology on the half-line](local-j1-metric.md)
- [Half-line oscillation modulus for Euclidean-valued paths](half-line-oscillation-modulus.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Half-line Skorokhod space with Euclidean values is Polish](local-j1-polish.md)
- [Vanishing and measurability of the Euclidean half-line oscillation modulus](half-line-modulus-regularity.md)

## Expansion

State the compact step-path approximation with values in a bounded region, and the estimates for the rational-time version of the boundedness hypothesis.

## Sources

- R. J. Williams, [*Summary of results on path spaces and convergence in distribution for stochastic processes*](https://mathweb.ucsd.edu/~williams/courses/m28917/pathspaceconv.pdf), October 2, 2017, §C.1, (4), p. 4, and §C.2, Proposition C.3 and its following remark, p. 6.
