# Scoring rules with unbounded distortion

Let $m \ge 3$ and let $F$ be a positional scoring rule on $m$ candidates with integer scores $\alpha_1, \dots, \alpha_m$ satisfying

$$\alpha_2 \ge \frac{1}{m - 1} \sum_{l \ne 2} \alpha_l.$$

Then for every number of voters $n$ that is a positive multiple of $m - 1$ there are a cardinal profile with equal utility sums and a derived ranking profile at which $F$, with ties broken toward least total utility, elects a candidate of total utility $0$ while every other candidate has total utility $n / (m - 1) > 0$; so $\Delta^n_m(F) = \infty$ for all such $n$, and $F$ has unbounded distortion.

## Depends on

- [Cardinal profile](cardinal-profile.md)
- [Total utility of a candidate](total-utility.md)
- [Ranking profile derived from utilities](derived-ranking-profile.md)
- [Positional scoring rule](positional-scoring-rule.md)
- [Distortion of a voting rule](cardinal-voting-distortion.md)
- [Unbounded distortion](unbounded-distortion.md)

## Proof depends on

None beyond the statement prerequisites; the proof of Proposition 2 gives each candidate other than candidate $1$ a block of $n/(m-1)$ voters with utility $1$ for it and $0$ elsewhere, and ranks candidate $1$ second on every ballot.

## Sources

- A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331, <https://doi.org/10.1007/11839354_23>; published version, on A. D. Procaccia's page: <https://procaccia.info/wp-content/uploads/2020/02/distortion.pdf>. Proposition 2, for integer score vectors; the source assumes $n \ge 2$ and $m \ge 3$ unless explicitly stated otherwise (Section 2).
