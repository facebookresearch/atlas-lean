# Partial sums under a drift condition

Let $P$ have nonnegative entries, $A$ be a set of
states, $g : X \to \mathbb{R}$ be nonnegative and $c > 0$ with
$\sum_y P(x, y)\, g(y) \le g(x) - c$ for every $x \notin A$. Then
$\sum_{t < n} \mathrm{hittingSurvival}\,P\,A\,t\,x \le g(x)/c$ for every $n$ and $x$.

## Sources

- derived here, by induction on `n`, as the main step of the additive drift theorem of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix C, Theorem 4), which the paper cites from Lehre and Witt (2013), where it is proved by optional stopping.
