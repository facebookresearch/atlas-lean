# Five candidates always suffice for a Condorcet winning set

Every election, with a finite nonempty set $V$ of voters, a finite nonempty set of candidates and a strict linear order of the candidates for each voter, admits a [Condorcet winning set](condorcet-winning-sets-and-condorcet-dimension.md) $S$ with $|S| \le 5$: for every candidate $a$ outside $S$, fewer than half of the voters prefer $a$ to every member of $S$. Equivalently, the Condorcet dimension of every election is at most $5$.

If there are at most five candidates, the set of all candidates is such a set.

## Remarks

The source's claims beyond the statement above. Song, Nguyen and Lin define a Condorcet winning set by allowing at most $\lfloor |V|/2 \rfloor$ voters to rank an outside candidate above all members of the set (§3, p. 8), which admits exactly half of the voters when $|V|$ is even. Their Theorem 1 with $k = 5$ gives a committee of at most five candidates that leaves at most $\lfloor \alpha |V| \rfloor$ such voters for each outside candidate, where $\alpha = \min_{0 \le \beta \le 1} \bigl(\beta + (1-\beta)^5\bigr) \approx 0.465008$ (§3, Theorem 1, p. 8, and Table 1, p. 9).

## Status

As of 2026-12-28, the least number of candidates that suffices for every election is $3$, $4$ or $5$: it is at least $3$ by [An election with fifteen voters and fifteen candidates has Condorcet dimension 3](election-with-condorcet-dimension-3.md) and at most $5$ by the statement above. Song, Nguyen and Lin note that a gap remains between their bound $5$ and the lower bound $3$ (arXiv:2506.22133v2, p. 5). Elkind, Lang and Saffidine knew no election of Condorcet dimension $4$ or more and posed finding one as an open question (IJCAI 2011, §4, p. 189). Charikar, Lassota, Ramakrishnan, Vetta and Wang proved the earlier bound of six candidates (arXiv:2411.03390v4, §1.1, Theorem 1 and the paragraph after it, p. 3) and conjectured a bound on $\alpha$-undominated committees which, as they note, would give at most three (arXiv:2411.03390v4, §5, Conjecture 1 and the remark after it, p. 25).

## Depends on

- [Condorcet winning sets and the Condorcet dimension](condorcet-winning-sets-and-condorcet-dimension.md)

## Proof depends on

- [Kakutani fixed-point theorem](../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)
- [Berge's maximum theorem: upper hemicontinuity of the maximizers](../../Topology/ordered-topological-spaces/hemicontinuity-of-set-valued-maps/berge-maximum-upper-hemicontinuous-argma.md)

## Sources

- Haoyu Song, Thành Nguyen and Young-San Lin, *A Few Good Choices*, Proceedings of the 2026 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2026), pp. 4861–4874, <https://doi.org/10.1137/1.9781611978971.175>. Version read: arXiv:2506.22133v2, related literature, p. 5 (a gap remains between the bound $5$ and the lower bound $3$); §3: the definitions of a Condorcet winning set and of $\alpha$-undominated sets (Definition 3.1), Theorem 1 and Corollary 3.1, p. 8, and Table 1 ($\alpha(5) \approx 0.465008$), p. 9; Appendix A, the proof of Theorem 4, which uses the fixed-point theorem of Kakutani and the maximum theorem, pp. 21–22. Numbering refers to that version. <https://arxiv.org/abs/2506.22133v2>
- Moses Charikar, Prasanna Ramakrishnan and Kangning Wang, *An Exposition of Five Candidates Suffice for a Majority*, arXiv:2606.14666v2 (2026), §1, Theorem 1, stated with the strict definition used here. The exposition is an unrefereed preprint. <https://arxiv.org/abs/2606.14666v2>
- Edith Elkind, Jérôme Lang and Abdallah Saffidine, *Choosing collectively optimal sets of alternatives based on the Condorcet criterion*, Proceedings of the Twenty-Second International Joint Conference on Artificial Intelligence (IJCAI 2011), pp. 186–191: §4, p. 189 (no election of Condorcet dimension $4$ or more is known, and finding one is posed as an open question). <https://www.ijcai.org/Proceedings/11/Papers/042.pdf>
- Moses Charikar, Alexandra Lassota, Prasanna Ramakrishnan, Adrian Vetta and Kangning Wang, *Six Candidates Suffice to Win a Voter Majority*, Proceedings of the 57th Annual ACM Symposium on Theory of Computing (STOC 2025), pp. 1590–1601, <https://doi.org/10.1145/3717823.3718235>. Version read: arXiv:2411.03390v4, §1.1, Theorem 1 and the paragraph after it, p. 3 (Condorcet dimension at most $6$); §5, Conjecture 1 and the remark after it, p. 25. <https://arxiv.org/abs/2411.03390v4>
