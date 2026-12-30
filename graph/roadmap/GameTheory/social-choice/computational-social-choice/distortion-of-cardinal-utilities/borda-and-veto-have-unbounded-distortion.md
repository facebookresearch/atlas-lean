# Borda and veto have unbounded distortion

For $m \ge 3$ candidates, the Borda rule ($\alpha_l = m - l$) and the veto rule ($\alpha_1 = \dots = \alpha_{m-1} = 1$, $\alpha_m = 0$) have unbounded distortion.

## Depends on

- [Borda rule](borda-rule.md)
- [Veto rule](veto-rule.md)
- [Unbounded distortion](unbounded-distortion.md)

## Proof depends on

- [Scoring rules with unbounded distortion](scoring-rules-with-unbounded-distortion.md)

## Sources

- A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331, <https://doi.org/10.1007/11839354_23>; published version, on A. D. Procaccia's page: <https://procaccia.info/wp-content/uploads/2020/02/distortion.pdf>. Corollary 1. Both score vectors satisfy the hypothesis of Proposition 2: for Borda, $\alpha_2 = m - 2$ and $\frac{1}{m-1}\sum_{l \ne 2} \alpha_l = \frac{m}{2} - 1 + \frac{1}{m-1} \le m - 2$ for $m \ge 3$; for veto, $\alpha_2 = 1 \ge \frac{m-2}{m-1}$.
