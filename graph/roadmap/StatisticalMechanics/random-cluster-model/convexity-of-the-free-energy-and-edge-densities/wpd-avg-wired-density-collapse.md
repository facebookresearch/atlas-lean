# Average wired density collapse at $q = 2$

Let $d,N \in \mathbb{N}$. For $n \in \mathbb{N}$ write $\Lambda_n = \{-n,\dots,n\}^d$ for the
[box of radius $n$](../infinite-volume-random-cluster-measures/infinite-volume-limits-invariance-mixing-connectivity/finite-and-infinite-volume-fk-measures-on-d/box-verts.md)
in $\mathbb{Z}^d$. The collapse condition at $q = 2$ is that for every edge $e$ of the
[nearest-neighbour graph](../infinite-volume-random-cluster-measures/infinite-volume-limits-invariance-mixing-connectivity/finite-and-infinite-volume-fk-measures-on-d/box-graph.md)
on $\Lambda_N$, [viewed as a pair of lattice sites](../infinite-volume-random-cluster-measures/infinite-volume-limits-invariance-mixing-connectivity/finite-and-infinite-volume-fk-measures-on-d/edge-incl.md),
and every $t \in \mathbb{R}$,

$$\rho^w_{\Lambda_n}(t) \to \theta^1_e(\sigma(t)) \quad (n \to \infty).$$

Here $\sigma(t) = \exp(t)/(1+\exp(t))$ is the [logistic function](fsc-logistic.md).
At $p = \sigma(t)$, $\rho^w_{\Lambda_n}(t)$ is the [average wired edge density](wpd-avg-wired-density.md)
on the nearest-neighbour graph of $\Lambda_n$, with its
[vertex boundary](../infinite-volume-random-cluster-measures/infinite-volume-limits-invariance-mixing-connectivity/finite-and-infinite-volume-fk-measures-on-d/box-boundary.md)
$\Lambda_n \setminus \Lambda_{n-1}$ wired together. The subtraction in $n-1$ stops at zero,
and the average is zero if there are no edges.

For $0 < p < 1$, the [wired edge density](../per-box-agreement-of-free-and-wired-random-clust/wired-edge-density.md)
$\theta^1_e(p)$ is the probability that $e$ is open under the
[wired infinite-volume random-cluster measure](../infinite-volume-random-cluster-measures/infinite-volume-limits-invariance-mixing-connectivity/finite-and-infinite-volume-fk-measures-on-d/wired-infinite-volume.md)
$\phi^1_{p,2}$, a chosen subsequential weak limit of the wired box measures on $\mathbb{Z}^d$.
For other $p$ the density is zero. If $d=0$ or $N=0$, the fixed box has no edges and the
condition is vacuous.
