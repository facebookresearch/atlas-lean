# Dimakis et al. storage–bandwidth tradeoff for regenerating codes

For distributed storage with node repair over any finite number of failures, a file of size B stored on n nodes with alpha per node and repair from d helpers each sending beta can be maintained exactly when B is at most the sum over i below k of min(alpha, (d-i)beta).

**Theorem (Dimakis et al., 2010).** Fix integers $1 \le k \le d \le n - 1$ and nonnegative rational numbers $\alpha, \beta, B$ (storage per node, download per helper and file size, measured in symbols of a common unit). A file of size $B$ is stored on $n$ nodes, each storing $\alpha$, so that any $k$ nodes suffice to reconstruct the file. In each *stage* one node fails and is replaced by a newcomer that downloads $\beta$ from each of $d$ surviving nodes, where the failed node and the set of helpers are chosen arbitrarily (adversarially); the newcomer stores $\alpha$ computed from the downloads (functional repair), and the any-$k$ reconstruction property must hold after every stage. Model the system by its finite information-flow graph up to stage $T$. Then:

1. (*Necessity*) For every horizon $T \ge k$, if a scheme guarantees any-$k$ reconstruction after every failure-and-helper sequence of length $T$, then

    $$
    B \le \sum_{i=0}^{k-1} \min\{\alpha,\ (d - i)\beta\}
    $$

    (witnessed already by a $k$-stage sequence in which the $i$-th newcomer, $i = 0, \dots, k - 1$, connects to $i$ earlier newcomers and $d - i$ surviving initial nodes, followed by a data collector connecting to those $k$ newcomers).
2. (*Sufficiency*) Conversely, if $(\alpha, \beta, B) \in \mathbb{Q}_{\ge 0}^3$ satisfies the displayed inequality, then after scaling $(\alpha, \beta, B)$ to integers by a common subpacketization factor, for every finite horizon $T \ge 0$ there is a linear scheme over a sufficiently large finite field (whose size may depend on $T$) that survives all failure-and-helper patterns of $T$ stages.

Taking the closure in $\mathbb{R}_{\ge 0}^2$ over feasible rational pairs $(\alpha, \beta)$ for a fixed real $B > 0$ yields the continuous storage–bandwidth tradeoff region bounded by the same inequality, whose extreme points are the minimum-storage point $\alpha = B/k$, $\beta = B/(k(d - k + 1))$ and the minimum-bandwidth point $\beta = 2B/(k(2d - k + 1))$, $\alpha = d\beta$.

## Expansion

Model the evolution of storage and repair up to stage $T$ as a finite information-flow graph: each stored node splits into an in-node and out-node joined by an edge of capacity $\alpha$, each repair download is an edge of capacity $\beta$, and each data collector connects to $k$ out-nodes with edges of infinite capacity. Reconstruction requires every source-to-collector min-cut to be at least $B$. Examining the $k$ nodes contacted by a collector in topological order shows that every source-to-collector cut has capacity at least $\sum_{i=0}^{k-1}\min\{\alpha, (d-i)\beta\}$, and for $T \ge k$ the sequential newcomer pattern above achieves this minimum cut exactly, giving necessity. Conversely, for integer-scaled parameters and any fixed finite $T$, achievability follows from linear network coding for multicast to the finitely many data collectors over a field large enough for that graph. Taking the closure of the rational feasible region yields the real-valued tradeoff curve and its two extreme points.

Key unstated prerequisites needed before this node is ready for formalization:

- Information-flow graphs of storage systems with repair up to a finite stage.
- Max-flow min-cut for multicast and linear network coding achievability over a sufficiently large field.
- Scaling of real parameters to integer subpacketization.

## Depends on

- [Ho et al. random linear network coding](ho-random-linear-network-coding.md)

## Proof depends on

- [Ho et al. random linear network coding](ho-random-linear-network-coding.md)
- [Koetter–Médard algebraic network coding](koetter-medard-algebraic-network-coding.md)

## Sources

- A. G. Dimakis, P. B. Godfrey, Y. Wu, M. J. Wainwright and K. Ramchandran, "Network coding for distributed storage systems", *IEEE Transactions on Information Theory* 56(9) (2010), 4539–4551, [doi:10.1109/TIT.2010.2054295](https://doi.org/10.1109/TIT.2010.2054295) (the min-cut bound on information-flow graphs and its achievability by linear network coding, and the minimum-storage and minimum-bandwidth points).
