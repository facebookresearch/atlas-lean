# Distortion of cardinal utilities

When voters hold nonnegative integer utilities with a common sum but report only the induced rankings, and ties in the election are broken toward a candidate of least total utility, a positional scoring rule with integer scores on $m \ge 3$ candidates whose second-place score is at least the average of the other scores, such as Borda or veto, can elect a candidate of zero total utility while every other candidate has positive total utility, whenever the number of voters is a positive multiple of $m - 1$. For three voters and two candidates, every single-winner rule, with winner set $F(P)=\{f(P)\}$ for each ranking profile $P$, has distortion greater than $1$.

## Idea

How much total utility can a voting rule lose when voters report rankings rather than utilities? Procaccia and Rosenschein measure this loss by the *distortion*, the worst ratio between the best total utility and the winner's, over utility profiles in which every voter's utilities add up to the same amount and over rankings consistent with them. The results below cover single-winner rules for three voters and two candidates and positional scoring rules such as Borda and veto.

## Statements

- [Scoring rules with unbounded distortion](scoring-rules-with-unbounded-distortion.md)
- [Borda and veto have unbounded distortion](borda-and-veto-have-unbounded-distortion.md): the main examples
- [Single-winner rules have distortion above one for three voters and two candidates](no-voting-rule-has-distortion-one.md)
- [Cardinal profile](cardinal-profile.md)
- [Total utility of a candidate](total-utility.md)
- [Ranking profile derived from utilities](derived-ranking-profile.md)
- [Distortion of a voting rule](cardinal-voting-distortion.md)
- [Unbounded distortion](unbounded-distortion.md)
- [Positional scoring rule](positional-scoring-rule.md)
- [Borda rule](borda-rule.md)
- [Veto rule](veto-rule.md)

## Sources

- A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331, <https://doi.org/10.1007/11839354_23>; published version, on A. D. Procaccia's page: <https://procaccia.info/wp-content/uploads/2020/02/distortion.pdf>.
