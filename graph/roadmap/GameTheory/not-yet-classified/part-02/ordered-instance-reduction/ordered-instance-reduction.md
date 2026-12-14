# Reduction to ordered instances for the maximin share

Let the agents form a nonempty finite
set $N$ and the goods a finite set $M$ of $m$ goods, and let agent $i$ value a bundle $S$ at
$v_i(S) = \sum_{g \in S} v_i(g)$, with real values $v_i(g)$. Let $\mu_i$ be agent $i$'s maximin
share: the maximum, over all allocations of the goods to the agents, of the smallest value $v_i(S)$
of a bundle $S$ of the allocation. Let $v'$ be the ordered instance, on the goods
$0, \dots, m - 1$, in which $v'_i(k)$ is the $(k + 1)$-th largest of agent $i$'s values. Then:
1. every agent's values in the ordered instance do not increase,
   $v'_i(0) \ge v'_i(1) \ge \dots \ge v'_i(m - 1)$, and they are her values in some order:
   $v'_i(k) = v_i(\sigma_i(k))$ for a bijection $\sigma_i$ from $\{0, \dots, m - 1\}$ to $M$;
2. every agent's maximin share is the same in both instances;
3. for every allocation $A'$ of the ordered instance, its choosing-sequence allocation $A$ of $M$
   gives every agent at least her value in $A'$: $v'_i(A'_i) \le v_i(A_i)$;
4. hence, for every real $\alpha$ and every allocation $A'$ of the ordered instance that gives
   every agent $i$ at least $\alpha \mu_i$, its choosing-sequence allocation also gives every
   agent $i$ at least $\alpha \mu_i$.
The choosing sequence has $m$ rounds, each of which lets one agent take a most valuable remaining
good.

Source's version: Bouveret and Lemaître take weights in $\mathbb{R}_+$ (Section 3) and show that
if the ordered instance has an allocation giving every agent her maximin share, then so does the
instance, by the picking protocol of the proof of Proposition 14, which makes every agent at least
as well off. Feige, Sapir and Tauber state 3 for nonnegative additive valuations
(Proposition 8). Garg and Taki state the reduction for $\alpha$-maximin-share allocations, with
$\alpha \in (0, 1)$ (Section 2.1.1, Lemma 3). Derived here: 1, 2 and 3 for real values of any sign,
and 4 for every real $\alpha$.

## Sources

- S. Bouveret and M. Lemaître, *Characterizing conflicts in fair division of indivisible goods using a scale of criteria*, Autonomous Agents and Multi-Agent Systems 30(2) (2016), 259–290, Section 6.1.3, Proposition 14 and its proof, and Example 9 (numbering of the authors' manuscript, the version read); U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*, Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022, 355–372, Section 1.3, Proposition 8 and its proof (numbering of arXiv:2104.04977v2, the version read); J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial Intelligence 300 (2021), 103547, Section 2.1.1, Lemma 3 (arXiv:1903.00029v2, the version read).
