# Uniqueness of the infinite cluster excludes a bounded two-point operator

Let $G$ be a [labelled bond graph](labelled-independent-bond-law.md) with vertex set $V$ and infinitely many vertices, which is connected, locally finite and quasi-transitive. For $p\in[0,1]$ let $\tau_p(x,y)$ be the probability that $x$ and $y$ are connected under independent retention of the labels with parameter $p$, and let $p_2$ and $p_u$ be the [two-point operator threshold](independent-bond-percolation-with-edge-labels/p.md) and the [uniqueness threshold](independent-bond-percolation-with-edge-labels/pu.md).

1. If $0\le q\le p\le1$ and some bounded operator on complex $\ell^2(V)$ has the matrix $\tau_p$, then some bounded operator has the matrix $\tau_q$, and its norm can be chosen at most that of the first one.
2. If at the parameter $p$ there is exactly one infinite cluster almost surely, then no bounded operator on complex $\ell^2(V)$ has the matrix $\tau_p$.
3. Consequently $p_2\le p_u$.

Neither vertex expansion nor amenability enters the statement.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)
- [Two-point kernel](independent-bond-percolation-with-edge-labels/two-point.md)
- [Bounded realization of the two-point kernel](independent-bond-percolation-with-edge-labels/operator-bounded.md)
- [Exactly one infinite cluster](independent-bond-percolation-with-edge-labels/unique-infinite-cluster.md)
- [Two-point operator threshold](independent-bond-percolation-with-edge-labels/p.md)
- [Uniqueness threshold](independent-bond-percolation-with-edge-labels/pu.md)
- [Locally finite](independent-bond-percolation-with-edge-labels/locally-finite.md)
- [Quasi-transitive](independent-bond-percolation-with-edge-labels/quasi-transitive.md)

## Proof depends on

- [Clusters grow with the parameter in the common-label coupling](independent-bond-percolation-with-edge-labels/cluster-retained-labels-mono.md)
- [Harris inequality for finitely dependent increasing events](../../../correlation-inequalities/harris-fkg-bk/harris-inequality/ih-harris-of-finite-depends-on.md)

## Expansion

First compare item 3 with T. Hutchcroft, *Percolation on hyperbolic graphs* (Geometric and Functional Analysis 29, 2019) (not read; unverified). A good expansion separates the domination of nonnegative matrices in item 1 from the lower bound $\tau_p(x,y)\ge\theta_p(x)\,\theta_p(y)$ under uniqueness, where $\theta_p(x)$ is the probability that the cluster of $x$ is infinite.

## Sources

- The inequality $p_2\le p_u$ is known; the statement in this form and the proof given with this page are derived here.
