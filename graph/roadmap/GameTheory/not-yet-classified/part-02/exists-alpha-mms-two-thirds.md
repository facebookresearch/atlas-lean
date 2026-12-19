# Two-thirds maximin share allocations always exist

Let $N$ be a nonempty finite set of
$n$ agents and $M$ a finite set of goods, and let agent $i$ value each good $g$ at $v_i(g) \ge 0$
and each bundle $S$ additively, $v_i(S) = \sum_{g \in S} v_i(g)$. Let $\mu_i$ be agent $i$'s
maximin share: the maximum, over the partitions of $M$ into $n$ bundles, some of which may be
empty, of the smallest value $v_i(S)$ of a bundle $S$ of the partition. Then there is a complete
allocation that is $\frac{2n}{3n - 1}$-MMS: it gives every agent $i$ a bundle worth at least
$\frac{2n}{3n - 1} \mu_i$ (`alphaMMSPredicates`). Hence, as $\frac{2n}{3n - 1} > \frac23$, there
is a complete $\frac23$-MMS allocation.

## Sources

- D. Kurokawa, A. D. Procaccia and J. Wang, "Fair enough: guaranteeing approximate maximin shares", Journal of the ACM 65(2) (2018), Article 8 (the published version, the version read: the copy on A. D. Procaccia's homepage), Theorem 3.1, whose first sentence states that a $\gamma_n$-MMS allocation exists, with $\gamma_n = \frac{2 n_{\mathrm{odd}}}{3 n_{\mathrm{odd}} - 1} > \frac23$ for the largest odd number $n_{\mathrm{odd}}$ at most $n$; the source proves it in Section 3.1 with its Algorithm 1, which uses picking, cut and choose for two players and envy-cycle elimination. The bound $\frac{2n}{3n - 1}$ for every $n$, which is $\gamma_n$ for odd $n$ and smaller for even $n$, is Theorem 1 of S. Barman and S. K. Krishnamurthy, "Approximation algorithms for maximin fair division", ACM Transactions on Economics and Computation 8(1) (2020), 1–28 (EC 2017); numbering of arXiv:1703.01851v3 (the version read), where it is proved by envy-cycle elimination on ordered instances. The proof here follows the route of J. Garg and S. Taki, "An improved approximation algorithm for maximin shares", Artificial Intelligence 300 (2021), 103547; numbering of arXiv:1903.00029v3 (the version read): the valid reductions $\{g_1\}$ and $\{g_n, g_{n+1}\}$ of Section 3.1, then bag filling from the bags $\{g_k, g_{2n+1-k}\}$ of equation (3) with the other goods (Section 3.2, Algorithm 3), run here at the ratio $\frac{2n}{3n - 1}$ rather than $\frac34$. The bound $\frac32 \cdot \frac{2n}{3n - 1} \mu_i$ on a bag that agent $i$ does not take, and the identity $r + (n - 1) \cdot \frac32 r = n$ for $r = \frac{2n}{3n - 1}$, are derived here.
