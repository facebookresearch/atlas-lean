# Positional scoring rule

Let $N$ be a finite electorate and $C$ a finite set of $m$ candidates with decidable equality. Fix integer scores $\alpha_1,\ldots,\alpha_m$. Given a profile $P$ of strict rankings, let $k_i(c)$ be the number of candidates voter $i$ ranks ahead of $c$. The *positional scoring rule* returns the [winner set](../../voting-rules-and-majority-relations/voting-rules/winners.md) of the [scoring score](../../voting-rules-and-majority-relations/voting-rules/scoring-score.md) for $w(k)=\alpha_{k+1}$: all candidates maximising

$$
s(c) = \sum_{i \in N} \alpha_{k_i(c)+1}.
$$

Thus the first position earns $\alpha_1$ and the last earns $\alpha_m$. Scores outside positions $1,\ldots,m$ are immaterial. With no voters every candidate ties at zero; with no candidates the winner set is empty.

## Sources

Source: [A. D. Procaccia and J. S. Rosenschein, *The Distortion of Cardinal Preferences in Voting*, CIA 2006 (§2.1, scoring protocols)][procaccia2006distortion] (not read; unverified). The source leaves the score domain unspecified (not read; unverified); here the scores are integers.

[procaccia2006distortion]: https://doi.org/10.1007/11839354_23
