# Valid reductions for the maximin share

Let $N$ be a finite set of $n$ agents and let the
goods be $g_1, \dots, g_m$. Let each agent $k$ value each good $g$ at $v_k(g) \ge 0$ and each
bundle $B$ of goods at $v_k(B) = \sum_{g \in B} v_k(g)$, with
$v_k(g_1) \ge v_k(g_2) \ge \dots \ge v_k(g_m)$ for every agent $k$ (an ordered instance). Agent
$k$'s maximin share $\mu_k$ is the maximum, over the partitions of the goods into $n$ bundles, some
of which may be empty, of the smallest value $v_k(B)$ of a bundle $B$ of the partition. Let $X$ be
an allocation that gives agent $i$ the bundle

* $S = \{g_1\}$, where $m \ge 1$, or
* $S = \{g_n, g_{n+1}\}$, where $m \ge n + 1$, or
* $S = \{g_{2n-1}, g_{2n}, g_{2n+1}\}$, where $m \ge 2n + 1$,

and gives each agent $j$ the bundle $X_j$. For each agent $j \ne i$, let $\mu_j'$ be the maximin
share of $j$ for the goods outside $S$ and the $n - 1$ agents other than $i$: the maximum, over
the partitions of the goods outside $S$ into $n - 1$ bundles, some of which may be empty, of the
smallest value to $j$ of a bundle. Then:

1. $\mu_j \le \mu_j'$ for every agent $j \ne i$;
2. for every $\alpha \ge 0$, if $v_i(S) \ge \alpha \mu_i$ and $v_j(X_j) \ge \alpha \mu_j'$ for every
   agent $j \ne i$, then $v_k(X_k) \ge \alpha \mu_k$ for every agent $k$; for $0 < \alpha \le 1$
   this says that $X$ is $\alpha$-MMS.

In the statement the goods are indexed from $0$, the good $g_r$ having index $r - 1$.

Source's version: Garg and Taki prove part 1 for an ordered instance in which every agent's
maximin share is normalized to $1$ (Section 3, p. 5), in Lemma 4, which also assumes
$v_i(S) \ge 3/4$; part 2 is their remark after Definition 1 that an $\alpha$-MMS allocation of the
reduced instance gives one of the original instance, for $\alpha \in (0, 1)$. Here the maximin
shares are not normalized, and the value bounds of part 2 hold for every $\alpha \ge 0$.

## Sources

- J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial Intelligence 300 (2021), 103547; numbering of arXiv:1903.00029v2 (the version read): Section 2.1.3, Definition 1, which is stated there for additive valuations, and Section 3.1, Lemma 4 with its proof, for the bundles $S_1$, $S_2$ and $S_3$, which is stated there for ordered instances with additive valuations normalized so that every maximin share is $1$. For $S = \{g_1\}$ also M. Ghodsi, M. HajiAghayi, M. Seddighin, S. Seddighin and H. Yami, *Fair allocation of indivisible goods: improvements and generalizations*, EC 2018; numbering of arXiv:1704.00222v3 (the version read): the proof of Lemma 3.1 (Appendix B), which is stated there for additive valuations; and U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*, WINE 2021; numbering of arXiv:2104.04977v2 (the version read): Proposition 9, which is stated there for additive valuations.
