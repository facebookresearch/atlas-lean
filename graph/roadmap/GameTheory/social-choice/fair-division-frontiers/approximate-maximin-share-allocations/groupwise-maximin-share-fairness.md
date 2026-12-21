# Groupwise maximin share fairness

Let $N$ be a set of agents and $M$ a finite set of indivisible goods, possibly empty. A complete allocation $X$ assigns every good to one agent; $X_i$ is the bundle assigned to $i$. Each agent $i$ gives each good $g$ a real value $v_i(g)$ and values a bundle $B$ by $v_i(B) = \sum_{g \in B} v_i(g)$.

For a nonempty finite group $S \subseteq N$ and $i \in S$, the **restricted maximin share** of $i$ is

$$
\mu_i^S(X) = \max_{(P_k)_{k \in S}} \min_{k \in S} v_i(P_k),
$$

where the maximum ranges over partitions of $\bigcup_{k \in S} X_k$ into one bundle $P_k$ per member of $S$. Bundles may be empty.

For $\alpha \in \mathbb{R}$, the allocation $X$ is **$\alpha$-groupwise maximin share fair** ($\alpha$-GMMS) if $v_i(X_i) \ge \alpha\,\mu_i^S(X)$ for every such group $S$ and every $i \in S$. If there are no agents, a complete allocation exists only when there are no goods, and the condition is vacuous.

In the [approximate maximin share](alpha-maximin-share-allocation.md) setting, $N = \{1, \dots, n\}$ with $n \ge 1$, all $v_i(g) \ge 0$, and $0 < \alpha \le 1$.

## Remarks

The source's claims beyond the statement above.

In that finite, nonnegative setting:

- Testing only two-element groups gives $\alpha$-pairwise maximin share fairness: $v_i(X_i) \ge \alpha\,\mu_i^{\{i,j\}}(X)$ for every pair of distinct agents $i,j$.
- Testing only $S = N$ gives $\alpha$-MMS: each agent's restricted share is their maximin share of all of $M$.

## Sources

- The two special cases are proved here in `MathlibExt.GameTheory.FairDivision.GroupwiseMaximinShare` (`forall_card_eq_two_iff_isAlphaPMMS` and `restrictedMaximinShare_univ_and_alphaMMS_iff`, respectively).
- S. Barman, A. Biswas, S. K. Krishnamurthy, Y. Narahari, "Groupwise Maximin Fair Allocation of Indivisible Goods", AAAI 2018, arXiv:1711.07621.
- G. Amanatidis, E. Markakis, A. Ntokos, "Multiple Birds with One Stone: Beating 1/2 for EFX and GMMS via Envy Cycle Elimination", AAAI 2020; Theoretical Computer Science 841 (2020), arXiv:1909.07650.
