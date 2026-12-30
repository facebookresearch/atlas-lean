# Single-winner rules have distortion above one for three voters and two candidates

For three voters and two candidates, let $f$ select one candidate at each profile $P$ of strict rankings and let $F(P)=\{f(P)\}$. Then $\Delta^3_2(F) > 1$.

Specifically, let $P$ be the profile in which voters $1$ and $3$ rank candidate $1$ first and voter $2$ ranks candidate $2$ first. There is a cardinal profile with a common positive utility sum for all voters such that $P$ is the only ranking profile derived from it and the total utility of $f(P)$ is strictly smaller than that of the other candidate.

## Depends on

- [Cardinal profile](cardinal-profile.md)
- [Total utility of a candidate](total-utility.md)
- [Ranking profile derived from utilities](derived-ranking-profile.md)
- [Distortion of a voting rule](cardinal-voting-distortion.md)

## Proof depends on

None beyond the statement prerequisites; the proof of Proposition 1 uses the utilities $(3, 2)$, $(0, 5)$, $(3, 2)$ of voters $1, 2, 3$ for candidates $1, 2$, with totals $6$ and $9$, against a rule electing candidate $1$, and $(5, 0)$, $(0, 5)$, $(5, 0)$, with totals $10$ and $5$, against a rule electing candidate $2$; both induce only the ranking profile above.

## Sources

- A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331, <https://doi.org/10.1007/11839354_23>; published version, on A. D. Procaccia's page: <https://procaccia.info/wp-content/uploads/2020/02/distortion.pdf>. Proposition 1.
